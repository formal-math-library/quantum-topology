import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.ConstantTuples
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.KernelAverages
import Canon.Lemmas.MainEquivalence.Zeros.Proofs.DivisorDegrees

/-!
# Sheaves with an action that is trivial at a point

A group acts on a prestack and on a sheaf on it, and fixes a point of the prestack.  The action on
the value of the sheaf at the point is trivial if this holds for a sheaf of which it is the direct
image.  So the permutations of a constant tuple of points of a curve act trivially on the direct
images of the functions of a degree.

## Main results

* `MainEquivalence.exists_map_move_eq_eqToHom`: direct images.
* `MainEquivalence.exists_map_move_timesAtPoint`: the functions of a degree at constant tuples.
-/

universe u

open CategoryTheory MonoidalCategory Opposite DerivedGeometry DerivedGeometry.Prestack
  LanglandsStatement LanglandsSpectral SatakeTheory SatakeTheory.Tori SatakeTheory.CoarseFunctor
  SatakeTheory.MainEquivalence AlgebraicGeometry InfinityCat LanglandsTheory LanglandsTheory.BunPicard
  ClassicalLanglands

noncomputable section

namespace MainEquivalence

section Functors

/-- Trivial moves of direct images. -/
theorem exists_map_eq_eqToHom_of_injective {C P E B : Type*} [Category* C] [Category* P]
    [Category* E] [Category* B] {S : C ⥤ C} {t : C ⥤ E} {q : C ⥤ P} {S' : P ⥤ P} {T : P ⥤ B}
    {q' : E ⥤ B} (h₁ : S ⋙ t = t) (h₂ : S' ⋙ T = T) (h₃ : q ⋙ T = t ⋙ q') {M : C} {R : P}
    {γ : q.obj M ⟶ R} {m : M ⟶ S.obj M} {n : R ⟶ S'.obj R}
    {e : q.obj (S.obj M) = S'.obj (q.obj M)} (hγ : q.map m ≫ eqToHom e ≫ S'.map γ = γ ≫ n)
    (hn : ∃ h, T.map n = eqToHom h) {e' : q'.obj (t.obj M) = T.obj (q.obj M)}
    (h : Function.Injective fun φ : t.obj M ⟶ t.obj M => q'.map φ ≫ eqToHom e' ≫ T.map γ) :
    ∃ h, t.map m = eqToHom h := by
  obtain ⟨d, hn⟩ := hn
  have k : t.obj (S.obj M) = t.obj M := Functor.congr_obj h₁ M
  refine ⟨k.symm, ?_⟩
  have h₄ := Functor.congr_hom h₃.symm m
  have h₅ := Functor.congr_hom h₂ γ
  have h₆ := congrArg T.map hγ
  simp only [Functor.comp_map, Functor.comp_obj, Functor.map_comp, eqToHom_map] at h₄ h₅ h₆
  have h₈ : T.map (q.map m) ≫ eqToHom ((Functor.congr_obj h₃ _).trans ((congrArg q'.obj k).trans
      e')) ≫ T.map γ = T.map γ := by
    rw [← cancel_mono (eqToHom d), ← hn, ← h₆, h₅]
    simp [hn]
  have h₇ : t.map m ≫ eqToHom k = 𝟙 (t.obj M) := h (by
    simp only [Functor.map_comp, eqToHom_map, Category.assoc, h₄,
      CategoryTheory.Functor.map_id, Category.id_comp, eqToHom_trans_assoc, h₈])
  rw [← cancel_mono (eqToHom k), h₇]
  simp

end Functors

section Tensor

variable {k : Type u} [Field k] [CharZero k] {P Z : Prestack k} {H : Type*} [Group H]
  {t : H → (P ⟶ P)} {ht : ∀ σ τ, t σ ≫ t τ = t (σ * τ)}

/-- Trivial moves of products with sheaves from a base. -/
theorem exists_map_move_ofBase_tensor {P' : Prestack k} {r : P ⟶ P'} (hr : ∀ σ, t σ ≫ r = r)
    (E : sheafColours P') (N : ActedSheaf ht) {x : Z ⟶ P} {σ : H} (hx : x ≫ t σ = x)
    (hN : ∃ h, (colourPullback x).map (N.move σ).hom = eqToHom h) :
    ∃ h, (colourPullback x).map (((ActedSheaf.ofBase hr E).tensor N).move σ).hom = eqToHom h :=
  exists_map_move_tensor _ N hx (exists_map_eq_eqToHom_of_eq _
    (h := (Functor.congr_obj (colourPullback_of_comp (hr σ)) E).symm) rfl) hN

end Tensor

section General

variable {k : Type u} [Field k] [CharZero k] {A W : Prestack k} {H : Type*} [Group H]
  {s : H → (W ⟶ W)} {hs : ∀ σ τ, s σ ≫ s τ = s (σ * τ)} {M : ActedSheaf hs}
  {r : ActedSheaf fun σ τ => prodMap_of_comp A (hs σ τ)}
  {γ : (colourPullback (prod.snd A W)).obj M.obj ⟶ r.obj}

/-- **Direct images of sheaves with an action** that is trivial at a point. -/
theorem exists_map_move_eq_eqToHom (hA : IsPerfectArtinStack A) (hγ : IsDirectImage _ γ)
    (hγ' : ∀ σ, (colourPullback (prod.snd A W)).map (M.move σ).hom ≫
      pullImage (prod.map_snd (𝟙 A) (s σ)) γ = γ ≫ (r.move σ).hom) {τ : point k ⟶ W}
    (hτ : ∀ σ, τ ≫ s σ = τ)
    (hr : ∀ σ, ∃ h, (colourPullback (atPoint A τ)).map (r.move σ).hom = eqToHom h) (σ : H) :
    ∃ h, (colourPullback τ).map (M.move σ).hom = eqToHom h := by
  have h : prod.fst A (point k) ≫ atPoint A τ = prod.map (𝟙 A) τ := by
    refine prod.hom_ext ?_ ?_
    · rw [Category.assoc, atPoint, prod.lift_fst, prod.map_fst]
    · rw [Category.assoc, atPoint, prod.lift_snd, prod.map_snd, ← Category.assoc]
      exact congrArg (· ≫ τ) (toPoint_ext _ _)
  exact exists_map_eq_eqToHom_of_injective (colourPullback_of_comp (hτ σ))
    (colourPullback_of_comp (prodMap_of_comp A (hτ σ)))
    ((colourPullback_of_comp (prod.map_snd _ _)).trans (colourPullback_of_comp rfl).symm) (hγ' σ)
    (exists_map_eq_eqToHom_of_comp (colourPullback_of_comp h) (hr σ))
    (hγ.pullImage hA τ _).1

end General

section Along

variable {k : Type u} [Field k] [CharZero k] {A S W : Prestack k} {H : Type*} [Group H]
  {s : H → (W ⟶ W)} (hs : ∀ σ τ, s σ ≫ s τ = s (σ * τ))
  (c : ActedObject (fun σ => sheafPullback (prod.map (𝟙 S) (s σ)))
    fun σ τ => sheafPullback_of_comp (prodMap_of_comp S (hs σ τ))) (a : A ⟶ S) {y : point k ⟶ W}

/-- Trivial moves along maps of the first factors. -/
theorem exists_map_move_alongFirst {σ : H}
    (hσ : ∃ h, (sheafPullback (atPoint S y)).map (c.move σ).hom = eqToHom h) :
    ∃ h, (colourPullback (atPoint A y)).map ((ActedSheaf.alongFirst a hs c).move σ).hom =
      eqToHom h :=
  c.exists_map_move_eq (fun σ => sheafPullback_comp_colourPullback (by
    rw [prod.map_map, prod.map_map]; simp only [Category.id_comp, Category.comp_id])) rfl
    (exists_map_eq_eqToHom_of_comp (comp_squares (sheafPullback_comp_toSheafColours (atPoint S y))
      ((colourPullback_of_comp rfl).trans (colourPullback_of_comp (atPoint_map S y a)).symm)) hσ)

end Along

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {W' V T : Prestack k} {G H : Type u}
  [CommRing G] [HopfAlgebra k G] [ConnectedSpace (PrimeSpectrum G)] [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)]
  {η : classifyingPoints k G ⟶ (prod V T).obj}
  (hη : IsClassifyingStack k G η) (hG : HopfAlgebra.IsReductive k G)
  (hW : IsPerfectArtinStack (localSystems X (prod V T))) {η' : classifyingPoints k H ⟶ V.obj}
  (hη' : IsClassifyingStack k H η') (hH : HopfAlgebra.IsReductive k H)
  (hV : IsPerfectArtinStack (localSystems X V)) {f : W' ⟶ prod V T}
  {c : (SheafClasses T)ˣ} {b : qcohHo.obj (op (ranSpread X (prod V T)))}
  {β : (sheafPullback (ranSpreadMap X f)).obj b ⟶ Tori.unitSheaf (ranSpread X W')}
  (d : FunctionDegrees c β) (hT : IsDerivedStack T.obj)
  (hT' : IsPerfectArtinStack T) (hf : SSet.leftFibrations (Hom.points f))
  (ha : IsAffineMorphism (Hom.points f))
  (hc : HasWeights T fun n : ℤ => ((c ^ n : (SheafClasses T)ˣ) : SheafClasses T)) (m : ℕ)

include hη hG hW hη' hH hV hT hT' hf ha hc in
/-- **The permutations of a constant tuple** act trivially on the functions of a degree at a point
of `T`, multiplied with a sheaf. -/
theorem exists_map_move_timesAtPoint (π : point k ⟶ T) (E : sheafColours (localSystems X V))
    {κ : Type u} [Unique κ] (q : ULift.{u} (Fin (m + 1)) → κ) (x : point k ⟶ tuplesDeRham X κ)
    (σ : Equiv.Perm (ULift.{u} (Fin (m + 1)))) :
    ∃ h, (colourPullback (atPoint (localSystems X V)
      (x ≫ tuplesDiagonal X q))).map ((d.timesAtPoint π E (m + 1)).move σ).hom = eqToHom h := by
  have h₁ : (x ≫ tuplesDiagonal X q) ≫ tuplesDiagonal X σ = x ≫ tuplesDiagonal X q := by
    rw [Category.assoc, ← tuplesDiagonal_comp]
    exact congrArg (fun q => x ≫ tuplesDiagonal X q) (Subsingleton.elim _ _)
  have h₂ (Y : Prestack k) : atPoint Y (x ≫ tuplesDiagonal X q) ≫
      prod.map (𝟙 Y) (tuplesDiagonal X σ) = atPoint Y (x ≫ tuplesDiagonal X q) := by
    rw [atPoint, prod.lift_map, Category.comp_id, Category.assoc, h₁]
  exact exists_map_move_ofBase_tensor _ E _ (h₂ _) (exists_map_move_alongFirst _ _ _
    ⟨_, d.map_atPoint_move hη hG hW hη' hH hV hT hT' hf ha hc m q x σ
      (Functor.congr_obj (sheafPullback_of_comp (h₂ _)) _).symm⟩)

end MainEquivalence

end
