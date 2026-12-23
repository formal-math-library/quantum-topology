import Canon.Lemmas.MainEquivalence.DegreeParts.TrivialActions
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.KernelValues

/-!
# Averages of products with a kernel, and their values

Let `S = A × L`, and let a finite group act on a sheaf on `S × W`.  If its product with a kernel,
which is trivial at a point of `L`, comes from a sheaf on `A × W`, then it is the inverse image of
the sheaf at this point, with its action.  At the points of `W` where the group acts trivially, this
isomorphism is the given one, up to an isomorphism on `A × W`.

## Main results

* `ActedSheaf.exists_equivariant_ofBase`: averages of isomorphisms with a product.
* `SatakeTheory.MainEquivalence.exists_equivariant_kernelAt`: products with a kernel.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Opposite DerivedGeometry DerivedGeometry.Prestack
  LanglandsSpectral
open SatakeTheory.CoarseFunctor (atPoint)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {H : Type*} [Group H]

section Moves

variable {P Q Y : Prestack k} {t : H → (P ⟶ P)} {ht : ∀ σ τ, t σ ≫ t τ = t (σ * τ)}
  {s : H → (Q ⟶ Q)} {hs : ∀ σ τ, s σ ≫ s τ = s (σ * τ)} {y : Y ⟶ Q} {σ : H}

/-- Maps that make two actions trivial do so for the product. -/
theorem exists_map_move_tensor (M N : ActedSheaf hs) (hy : y ≫ s σ = y)
    (hM : ∃ h, (colourPullback y).map (M.move σ).hom = eqToHom h)
    (hN : ∃ h, (colourPullback y).map (N.move σ).hom = eqToHom h) :
    ∃ h, (colourPullback y).map ((M.tensor N).move σ).hom = eqToHom h := by
  obtain ⟨h, hM⟩ := hM
  obtain ⟨h', hN⟩ := hN
  have h₁ := restrictArrow_μ hy M.obj N.obj
  have e := Functor.congr_obj (colourPullback_of_comp hy) (M.obj ⊗ N.obj)
  refine ⟨e.symm, (cancel_mono (eqToHom e)).1 ?_⟩
  rw [restrictArrow] at h₁
  simp only [ActedSheaf.tensor, Iso.trans_hom, tensorIso_hom, Functor.Monoidal.μIso_hom,
    Functor.map_comp, Functor.Monoidal.map_tensor, hM, hN, Category.assoc, h₁]
  simp [tensorHom_comp_tensorHom_assoc]

namespace ActedSheaf

variable (hs) in
/-- Maps that make an action trivial, and inverse images. -/
theorem exists_map_pullback_move_eq {p : Q ⟶ P} (hp : ∀ σ, s σ ≫ p = p ≫ t σ) (R : ActedSheaf ht)
    {z : Y ⟶ P} (hy : y ≫ p = z) (h : ∃ h, (colourPullback z).map (R.move σ).hom = eqToHom h) :
    ∃ h, (colourPullback y).map ((R.pullback hs p hp).move σ).hom = eqToHom h :=
  R.exists_map_move_eq _ (colourPullback_of_comp hy) h

/-- Maps that make an action trivial, in the monoidal homotopy categories. -/
theorem exists_map_ofSheaf_move_eq
    {hP : ∀ σ τ, sheafPullback (t τ) ⋙ sheafPullback (t σ) = sheafPullback (t (σ * τ))}
    {p : Q ⟶ P} (hp : ∀ σ, s σ ≫ p = p ≫ t σ) (c : ActedObject (fun σ => sheafPullback (t σ)) hP)
    {T : Prestack k} {x : T ⟶ P} {z : Y ⟶ T} (w : z ≫ x = y ≫ p)
    (h : ∃ h, (sheafPullback x).map (c.move σ).hom = eqToHom h) :
    ∃ h, (colourPullback y).map ((ofSheaf hs hp c).move σ).hom = eqToHom h :=
  ActedObject.exists_map_move_eq c _ (comp_squares (sheafPullback_comp_toSheafColours x)
    ((colourPullback_of_comp w).trans (colourPullback_comp rfl))).symm
      (exists_map_eq_eqToHom_of_comp rfl h)

/-- **Averages of isomorphisms with a product** over a finite group, with their inverse images along
maps that make the actions trivial. -/
theorem exists_equivariant_ofBase [Finite H] {v : P ⟶ Q} (hv : ∀ σ, t σ ≫ v = v ≫ s σ) {p : Q ⟶ P}
    (hp : ∀ σ, s σ ≫ p = p ≫ t σ) (h : v ≫ p = 𝟙 P) (R : ActedSheaf ht) (C : ActedSheaf hs)
    {θ : R.obj ≅ (C.pullback ht v hv).obj} (hθ : R.IsEquivariant (C.pullback ht v hv) θ.hom)
    {Q' B : Prestack k} {b' : Q ⟶ Q'} {hb' : ∀ σ, s σ ≫ b' = b'} {b : P ⟶ B}
    (hb : ∀ σ, t σ ≫ b = b) {G : sheafColours Q'} {G' : sheafColours B} (e : (colourPullback v).obj
      ((colourPullback b').obj G) = (colourPullback b).obj G') (i : G' ≅ 𝟙_ (sheafColours B))
    {K : ActedSheaf hs} (hK : K = ofBase hb' G) {M : sheafColours P}
    (φ₀ : (colourPullback p).obj M ≅ (C.tensor K).obj)
    (hi : ∀ g : (colourPullback p).obj R.obj ⟶ (colourPullback p).obj R.obj,
      IsIso ((colourPullback v).map g) → IsIso g) :
    ∃ (φ : (R.pullback hs p hp).obj ≅ (C.tensor K).obj) (ρ : R.obj ≅ M),
      (R.pullback hs p hp).IsEquivariant (C.tensor K) φ.hom ∧
      ∀ y : Y ⟶ Q, (∀ σ, y ≫ s σ = y) →
        (∀ σ, ∃ h, (colourPullback (y ≫ p)).map (R.move σ).hom = eqToHom h) →
          (∀ σ, ∃ h, (colourPullback y).map (C.move σ).hom = eqToHom h) →
            (colourPullback y).map φ.hom =
              (colourPullback y).map ((colourPullback p).map ρ.hom ≫ φ₀.hom) := by
  obtain ⟨ρ₁, hρ₁⟩ : ∃ ρ₁ : (C.pullback ht v hv).obj ≅ ((C.tensor K).pullback ht v hv).obj,
      (C.pullback ht v hv).IsEquivariant ((C.tensor K).pullback ht v hv) ρ₁.hom := by
    subst hK
    exact C.exists_iso_pullback_tensor hv hb' hb e i
  let e : R.obj ≅ M := (θ ≪≫ ρ₁) ≪≫ (colourPullback v).mapIso φ₀.symm ≪≫
    eqToIso (Functor.congr_obj (colourPullback_comp_section h) M)
  obtain ⟨φ, hφ, ρ, h'⟩ := R.exists_pullback_iso hv hp h (C.tensor K) (ρ := θ ≪≫ ρ₁) (hθ.comp hρ₁)
    ((colourPullback p).mapIso e ≪≫ φ₀) hi
  refine ⟨φ, ρ ≪≫ e, hφ, fun y hy h₁ h₂ => (h' y hy
    (fun σ => exists_map_pullback_move_eq hs hp R rfl (h₁ σ)) fun σ =>
      exists_map_move_tensor C K (hy σ) (h₂ σ)
        (ActedObject.exists_map_move_eq_of_eq hK _ σ)).trans (congrArg _ ?_)⟩
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ φ₀.hom) ((colourPullback p).map_comp ρ.hom e.hom).symm)

end ActedSheaf

end Moves

/-- Maps of `W` that fix a point fix it over `S`. -/
theorem factorsAt_comp_map {k : Type u} [Field k] {A L S W : Prestack k} (p : S ⟶ A) (b : S ⟶ L)
    {τ : point k ⟶ W} {s : W ⟶ W} (h : τ ≫ s = τ) :
    factorsAt p b τ ≫ prod.map (𝟙 A) (prod.map (𝟙 L) s) = factorsAt p b τ := by
  rw [factorsAt, prod.lift_map, prod.lift_map, Category.comp_id, Category.comp_id, Category.assoc,
    h]

variable {A L S V W : Prestack k} {p : S ⟶ A} {b : S ⟶ L} [IsIso (prod.lift p b)]
  {K : sheafColours (prod L V)} {f : W ⟶ V}

/-- Values at a point of composites. -/
theorem kernelAt_eq {τ : point k ⟶ W} {R R' : sheafColours (prod A W)}
    {C : sheafColours (prod S W)} {φ' : (colourPullback (prod.map (𝟙 A) (prod.snd L W))).obj R' ⟶
      (colourPullback (overFactors p b W)).obj C ⊗
        (colourPullback (prod.map (𝟙 A) (prod.map (𝟙 L) f))).obj
          ((colourPullback (prod.snd A (prod L V))).obj K)} {ρ : R' ⟶ R}
    {φ : (colourPullback (prod.map (𝟙 A) (prod.snd L W))).obj R ⟶
      (colourPullback (overFactors p b W)).obj C ⊗
        (colourPullback (prod.map (𝟙 A) (prod.map (𝟙 L) f))).obj
          ((colourPullback (prod.snd A (prod L V))).obj K)}
    (h : (colourPullback (factorsAt p b τ)).map φ' =
      (colourPullback (factorsAt p b τ)).map ((colourPullback _).map ρ ≫ φ)) :
    kernelAt τ φ' = (colourPullback p).map ((colourPullback (atPoint A τ)).map ρ) ≫
      kernelAt τ φ := by
  have h₁ := Functor.congr_hom ((colourPullback_comp rfl).symm.trans
    ((congrArg colourPullback (factorsAt_comp p b τ)).trans (colourPullback_comp rfl))) ρ
  simp only [Functor.comp_map, Functor.comp_obj] at h₁
  rw [kernelAt, kernelAt, h, Functor.map_comp, h₁]
  simp

variable {s : H → (W ⟶ W)} {hs : ∀ σ τ, s σ ≫ s τ = s (σ * τ)}
  {c : ActedObject (fun σ => sheafPullback (prod.map (𝟙 S) (s σ)))
    fun σ τ => sheafPullback_of_comp (prodMap_of_comp S (hs σ τ))}

/-- **Products with a kernel that is trivial at a point**, with their values where the action is
trivial. -/
theorem exists_equivariant_kernelAt [Finite H] (hf : ∀ σ, s σ ≫ f = f) {a : A ⟶ S} (o : point k ⟶ L)
    (ha : a ≫ p = 𝟙 A) (ha' : a ≫ b = toPoint A ≫ o)
    (hK : pullbackClass (prod.lift (toPoint V ≫ o) (𝟙 V)) (toSkeleton K) = 1)
    (hi : ∀ {M N : sheafColours (prod A W)} (g : (colourPullback (prod.snd L (prod A W))).obj M ⟶
      (colourPullback (prod.snd L (prod A W))).obj N),
        IsIso ((colourPullback (prod.lift (toPoint _ ≫ o) (𝟙 (prod A W)))).map g) → IsIso g)
    {R : sheafColours (prod A W)} (φ₀ : (colourPullback (prod.map (𝟙 A) (prod.snd L W))).obj R ≅
      (colourPullback (overFactors p b W)).obj ((toSheafColours _).obj c.obj) ⊗
        (colourPullback (prod.map (𝟙 A) (prod.map (𝟙 L) f))).obj
          ((colourPullback (prod.snd A (prod L V))).obj K)) :
    ∃ (φ : (ActedSheaf.overProduct hs L (ActedSheaf.alongFirst a hs c)).obj ≅
        ((ActedSheaf.overFactors p b hs c).tensor (ActedSheaf.ofKernel hs hf A K)).obj)
      (ρ : (ActedSheaf.alongFirst a hs c).obj ≅ R),
      (ActedSheaf.overProduct hs L (ActedSheaf.alongFirst a hs c)).IsEquivariant
        ((ActedSheaf.overFactors p b hs c).tensor (ActedSheaf.ofKernel hs hf A K)) φ.hom ∧
      ∀ τ : point k ⟶ W, (∀ σ, τ ≫ s σ = τ) →
        (∀ σ, ∃ h, (sheafPullback (atPoint S τ)).map (c.move σ).hom = eqToHom h) →
          kernelAt τ φ.hom = (colourPullback p).map ((colourPullback (atPoint A τ)).map ρ.hom) ≫
            kernelAt τ φ₀.hom := by
  obtain ⟨i⟩ := CategoryTheory.toSkeleton_eq_toSkeleton_iff.1
    (((Tori.toSkeleton_colourPullback _ K).trans hK).trans rfl : toSkeleton _ = toSkeleton (𝟙_ _))
  obtain ⟨θ, hθ⟩ := ActedSheaf.exists_iso_atPoint o hs c ha ha'
  obtain ⟨φ, ρ, hφ, h⟩ := (ActedSheaf.alongFirst a hs c).exists_equivariant_ofBase (Y := S)
    (fun σ => map_middleSection o (s σ)) (fun _ => (prodMap_of_comp A (prod.map_snd _ _)).trans
      (prodMap_of_comp A rfl).symm) (middleSection_snd o) (ActedSheaf.overFactors p b hs c) hθ
    (b' := prod.map (𝟙 A) (prod.map (𝟙 L) f))
    (hb' := fun σ => prodMap_of_comp A (prodMap_of_comp L (hf σ)))
    (G := (colourPullback (prod.snd A (prod L V))).obj K) (b := prod.snd A W ≫ f) (fun σ => by
      rw [← Category.assoc, prod.map_snd, Category.assoc, hf])
    ((congrArg (colourPullback (middleSection A W o)).obj
      (Functor.congr_obj (colourPullback_of_comp rfl) K)).trans
        (colourPullback_obj_eq (middleSection_kernel o f) K)) i
    (K := ActedSheaf.ofKernel hs hf A K) rfl φ₀ fun g => isIso_of_isIso_middleSection o hi g
  refine ⟨φ, ρ, hφ, fun τ hτ hc => kernelAt_eq (h (factorsAt p b τ)
    (fun σ => factorsAt_comp_map p b (hτ σ)) ?_ fun σ =>
      ActedSheaf.exists_map_ofSheaf_move_eq _ c (z := 𝟙 S) (by
        rw [factorsAt_overFactors, Category.id_comp]) (hc σ))⟩
  rw [factorsAt_comp]
  exact fun σ => ActedSheaf.exists_map_ofSheaf_move_eq _ c (z := p ≫ a) (by
    rw [Category.assoc, Category.assoc, CoarseFunctor.atPoint_map]) (hc σ)

end SatakeTheory.MainEquivalence

end
