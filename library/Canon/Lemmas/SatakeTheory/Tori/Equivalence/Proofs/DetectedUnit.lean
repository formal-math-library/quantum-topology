import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.PointShifts
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.PointedLoops
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.UniversalPairing

/-!
# Functors that kill no functions of degree one

Let `T` be an equivalence from sheaves on `W` to sheaves on `D` and let `O` represent the values of
`T` at the trivial points of classifying stacks of `𝔾ₘ` over `D`.  Let `F` be a functor of sheaves
on `W` that keeps restrictions of `T` and the object whose transform is the structure sheaf.  Then a
universal morphism `O ⟶ F O` kills no morphism of degree minus one if classes of degree two on `D`
that vanish on the classifying stacks are detected by these restrictions.

See more: Laumon, *Transformation de Fourier généralisée*, Section 6.

## Main results

* `SatakeTheory.Tori.exists_scalars_shift_point`: the endomorphisms of the shifts of the unit.
* `SatakeTheory.Tori.eq_zero_of_comp_universal_of_detects`.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated SSet InfinityCat
  InfinityFoundations DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral
  LanglandsSpectral.RK1 LanglandsStatement.RankOne ClassicalLanglands

noncomputable section

namespace SatakeTheory.Tori

section

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D] {R : Type*}
  [Semiring R] (F : C ⥤ D) [F.Additive] {L : C} {M : D} (j : F.obj L ≅ M)

/-- Scalars on an object are scalars on its values. -/
theorem exists_ringHom_map (ρ : R →+* End L) :
    ∃ σ : R →+* End M, ∀ c, σ c = j.inv ≫ F.map (ρ c) ≫ j.hom :=
  ⟨{  toFun c := j.inv ≫ F.map (ρ c) ≫ j.hom
      map_one' := by simp [End.one_def]
      map_mul' a b := by simp [End.mul_def]
      map_zero' := by simp
      map_add' a b := by
        have : F.map (ρ (a + b)) = F.map (ρ a) + F.map (ρ b) := by rw [map_add]; exact F.map_add
        rw [this]
        simp }, fun _ => rfl⟩

/-- Scalars on the values of a fully faithful functor are scalars on the object. -/
theorem exists_ringHom_preimage [F.Full] [F.Faithful] (σ : R →+* End M) :
    ∃ ρ : R →+* End L, ∀ c, F.map (ρ c) = j.hom ≫ σ c ≫ j.inv :=
  ⟨{  toFun c := F.preimage (j.hom ≫ σ c ≫ j.inv)
      map_one' := F.map_injective (by simp [End.one_def])
      map_mul' a b := F.map_injective (by simp [End.mul_def])
      map_zero' := F.map_injective (by simp)
      map_add' a b := F.map_injective (by
        rw [F.map_preimage, map_add]
        refine ((congrArg (j.hom ≫ ·) (Preadditive.add_comp _ _ _ _ _ _)).trans
          (Preadditive.comp_add _ _ _ _ _ _)).trans ?_
        exact ((F.map_add).trans (by simp)).symm) }, fun _ => F.map_preimage _⟩

end

/-- Two functors that agree after restriction take a morphism to restrictions that agree up to
isomorphisms. -/
theorem exists_iso_comp_map_comp {A B C : Type*} [Category* A] [Category* B] [Category* C]
    {T : A ⥤ B} {F : A ⥤ A} {R : B ⥤ C} (β : F ⋙ T ⋙ R ≅ T ⋙ R) {K K' : A} (i : F.obj K ≅ K)
    (i' : F.obj K' ≅ K') {M M' : B} (j : T.obj K ≅ M) (j' : T.obj K' ≅ M') {t : K ⟶ K'} {τ : M ⟶ M'}
    (h : T.map t = j.hom ≫ τ ≫ j'.inv) {N N' : C} (e : R.obj M ≅ N) (e' : R.obj M' ≅ N') :
    ∃ (p : N ≅ N) (q : N' ≅ N'), e.inv ≫ R.map (j.inv ≫ T.map i.inv ≫ T.map (F.map t) ≫
      T.map i'.hom ≫ j'.hom) ≫ e'.hom = p.hom ≫ (e.inv ≫ R.map τ ≫ e'.hom) ≫ q.hom := by
  have hβ : R.map (T.map (F.map t)) = β.hom.app K ≫ R.map (T.map t) ≫ β.inv.app K' := by
    have h := β.hom.naturality t
    simp only [Functor.comp_map] at h
    rw [← reassoc_of% h]
    simp
  refine ⟨e.symm ≪≫ R.mapIso (j.symm ≪≫ T.mapIso i.symm) ≪≫ β.app K ≪≫ R.mapIso j ≪≫ e,
    e'.symm ≪≫ R.mapIso j'.symm ≪≫ (β.app K').symm ≪≫ R.mapIso (T.mapIso i' ≪≫ j') ≪≫ e', ?_⟩
  simp [hβ, h]

attribute [local instance] DivisionRing.toRatAlgebra quasicategory_hoSheaves preadditive_hoSheaves
  hasShift_hoSheaves hasZeroObject_hoSheaves additive_shift_hoSheaves pretriangulated_hoSheaves

variable {k : Type u} [Field k] [CharZero k]
  {L : hoFunctor.obj (QCoh (point k) : SSet.{u + 1})}

/-- **The endomorphisms of the shifts of the unit of the point** are the scalars. -/
theorem exists_scalars_shift_point {n : ℤ} (i : L ≅ (unitSheaf (point k))⟦n⟧) :
    ∃ ρ : k →+* End L, Function.Bijective ρ := by
  let T := hoPullback (toPoint (deRham (point k)))
  have : T.IsEquivalence := isEquivalence_hoPullback_toPoint_deRham k
  have := additive_hoPullback (toPoint (deRham (point k)))
  obtain ⟨r⟩ := nonempty_iso_hoPullback_shift (toPoint (deRham (point k))) n
  obtain ⟨σ, -⟩ := exists_ringEquiv_end (isShiftedField_shift
    (isShiftedField_structureSheaf (k := k)) n)
  let j := T.mapIso i ≪≫ r
  obtain ⟨ρ, hρ⟩ := exists_ringHom_preimage T j (σ : k →+* End _)
  refine ⟨ρ, fun a b h => σ.injective ?_, fun θ =>
    ⟨σ.symm (j.inv ≫ T.map θ ≫ j.hom), T.map_injective ?_⟩⟩
  · have h := congrArg T.map h
    rw [hρ, hρ] at h
    simpa using h
  · rw [hρ]
    simp

/-- The unit of the final prestack is not zero. -/
theorem id_unitSheaf_base_ne_zero : 𝟙 (unitSheaf (ClassicalPrestack.base k).deRham) ≠ 0 := by
  let q := toPoint (ClassicalPrestack.base k).deRham
  have : (hoPullback q).IsEquivalence :=
    isEquivalence_hoFunctor_map (isEquivalence_underlyingPullback_toPoint_base k)
  have := additive_hoPullback q
  let e := eqToHom (hoPullback_obj_unitSheaf q)
  refine fun h => id_unit_ne_zero_point k ((hoPullback q).map_injective ?_)
  rw [← cancel_mono e, (hoPullback q).map_id, (hoPullback q).map_zero, zero_comp, Category.id_comp,
    ← Category.comp_id e, h, comp_zero]

variable (k) in
/-- Pullback to the trivial point of `pt/𝔾ₘ`. -/
abbrev pullbackTrivialPoint : hoFunctor.obj (QCoh
      (ClassicalPrestack.deRham (k := k) (classifyingGm (CommRingCat.of k))) : SSet.{u + 1}) ⥤
    hoFunctor.obj (QCoh (ClassicalPrestack.base k).deRham : SSet.{u + 1}) :=
  hoPullback (ClassicalPrestack.deRhamMap (k := k) (trivialPointGm (CommRingCat.of k)))

variable {W D : Prestack k} {J : Type*} [Fintype J]
  {T : hoFunctor.obj (QCoh W : SSet.{u + 1}) ⥤ hoFunctor.obj (QCoh D : SSet.{u + 1})}
  [T.CommShift ℤ] [T.IsTriangulated] [T.IsEquivalence]
  {F : hoFunctor.obj (QCoh W : SSet.{u + 1}) ⥤ hoFunctor.obj (QCoh W : SSet.{u + 1})}
  [F.CommShift ℤ] [F.IsTriangulated]

/-- **Functors that kill no morphisms of degree minus one.** -/
theorem eq_zero_of_comp_universal_of_detects
    -- classifying stacks over `D`
    (z : J → (ClassicalPrestack.deRham (k := k) (classifyingGm (CommRingCat.of k)) ⟶ D))
    {O K : hoFunctor.obj (QCoh W : SSet.{u + 1})}
    {κ : ∀ j, unitSheaf (ClassicalPrestack.base k).deRham ⟶
      (pullbackTrivialPoint k).obj ((hoPullback (z j)).obj (T.obj O))}
    (hκ : ∀ j N, Function.Bijective fun w : O ⟶ N =>
      κ j ≫ (pullbackTrivialPoint k).map ((hoPullback (z j)).map (T.map w)))
    -- an object whose transform is the structure sheaf
    (iK : T.obj K ≅ unitSheaf D) (hK : Nonempty (F.obj K ≅ K))
    -- restrictions that the functor keeps
    {ι : Type*} {S : J → ι → Prestack k} (b : ∀ j n, S j n ⟶ D)
    (hb : ∀ j n, Nonempty (F ⋙ T ⋙ hoPullback (b j n) ≅ T ⋙ hoPullback (b j n)))
    -- classes of degree two
    (i : L ≅ (unitSheaf (point k))⟦(2 : ℤ)⟧)
    (ev : J → (unitSheaf D ⟶ (hoPullback (toPoint D)).obj L))
    (hdet : ∀ (j : J) (w : J → (L ⟶ L)) (τ : unitSheaf D ⟶ (hoPullback (toPoint D)).obj L),
      pointClassPullback (z j) τ = 0 →
        (∀ n, ∃ (p : unitSheaf (S j n) ≅ unitSheaf (S j n))
            (q : (hoPullback (toPoint (S j n))).obj L ≅ (hoPullback (toPoint (S j n))).obj L),
          pointClassPullback (b j n) τ = p.hom ≫ pointClassPullback (b j n)
            (∑ i, ev i ≫ (hoPullback (toPoint D)).map (w i)) ≫ q.hom) → w j = 0)
    -- the universal morphism
    {η : O ⟶ F.obj O} (hη : ∀ N, Function.Bijective fun w : O ⟶ N => η ≫ F.map w)
    (hO : ∀ x : O⟦(1 : ℤ)⟧ ⟶ O⟦(1 : ℤ)⟧, x ≠ 0 → IsIso x) {g : J → (O⟦(1 : ℤ)⟧ ⟶ O)}
    (hg : ∀ v, ∃ x : J → (O⟦(1 : ℤ)⟧ ⟶ O⟦(1 : ℤ)⟧), v = ∑ j, x j ≫ g j)
    {v : O⟦(1 : ℤ)⟧ ⟶ O} (hv : v ≫ η = 0) : v = 0 := by
  cases isEmpty_or_nonempty J with
  | inl h =>
    obtain ⟨x, rfl⟩ := hg v
    exact Finset.sum_of_isEmpty _
  | inr h =>
    choose cs ts using fun {S T : Prestack k} (φ : S ⟶ T) => exists_isTriangulated_hoPullback φ
    let : ∀ {S T : Prestack k} (φ : S ⟶ T), (hoPullback φ).CommShift ℤ := cs
    have : ∀ {S T : Prestack k} (φ : S ⟶ T), (hoPullback φ).IsTriangulated := ts
    obtain ⟨j₀⟩ := h
    let V (j : J) := T ⋙ hoPullback (z j) ⋙ pullbackTrivialPoint k
    have hV (j : J) : (V j).obj K ≅ unitSheaf (ClassicalPrestack.base k).deRham :=
      (hoPullback (z j) ⋙ pullbackTrivialPoint k).mapIso iK ≪≫ eqToIso (by
        rw [Functor.comp_obj, hoPullback_obj_unitSheaf, hoPullback_obj_unitSheaf])
    -- the scalars
    obtain ⟨ρ, hρ⟩ := exists_scalars_shift_point i
    obtain ⟨K₂, ⟨m⟩⟩ := Functor.EssSurj.mem_essImage (F := T) ((hoPullback (toPoint D)).obj L)
    obtain ⟨σ, hσ⟩ := exists_ringHom_map (hoPullback (toPoint D)) (Iso.refl _) ρ
    obtain ⟨s, hs⟩ := exists_ringHom_preimage T m σ
    have hs' (c : k) : T.map (s c) = m.hom ≫ (hoPullback (toPoint D)).map (ρ c) ≫ m.inv := by
      rw [hs, hσ]
      simp
    obtain ⟨r⟩ := nonempty_iso_hoPullback_shift (toPoint D) 2
    let i₂ : K₂ ≅ K⟦(2 : ℤ)⟧ := T.preimageIso (m ≪≫ (hoPullback (toPoint D)).mapIso i ≪≫ r ≪≫
      (shiftFunctor _ (2 : ℤ)).mapIso iK.symm ≪≫ ((T.commShiftIso (2 : ℤ)).app K).symm)
    let t (j : J) : K ⟶ K₂ := T.preimage (iK.hom ≫ ev j ≫ m.inv)
    let G := hoPullback (z j₀) ⋙ pullbackTrivialPoint k
    have hB : (hoPullback (toPoint (ClassicalPrestack.base k).deRham)).IsEquivalence :=
      isEquivalence_hoFunctor_map (isEquivalence_underlyingPullback_toPoint_base k)
    have : (hoPullback (toPoint D) ⋙ G).IsEquivalence := by
      have e : hoPullback (toPoint D) ⋙ G =
          hoPullback (toPoint (ClassicalPrestack.base k).deRham) := by
        refine Eq.trans ?_ (congrArg hoPullback (toPoint_ext
          (ClassicalPrestack.deRhamMap (k := k) (trivialPointGm (CommRingCat.of k)) ≫ z j₀ ≫
            toPoint D) _))
        rw [hoPullback_comp, hoPullback_comp]
        rfl
      rwa [e]
    have hVs (θ : (V j₀).obj K₂ ⟶ (V j₀).obj K₂) : ∃ c, θ = (V j₀).map (s c) := by
      obtain ⟨θ', hθ'⟩ := (hoPullback (toPoint D) ⋙ G).map_surjective
        (G.map m.inv ≫ θ ≫ G.map m.hom)
      obtain ⟨c, rfl⟩ := hρ.2 θ'
      refine ⟨c, ?_⟩
      rw [← cancel_epi (G.map m.inv), ← cancel_mono (G.map m.hom), Category.assoc, ← hθ']
      change G.map _ = (G.map m.inv ≫ G.map (T.map (s c))) ≫ G.map m.hom
      rw [hs', ← G.map_comp, ← G.map_comp]
      simp
    refine eq_zero_of_comp_universal (V := V j₀) (hκ j₀) (hV j₀) (fun n hn θ => ?_) ?_ i₂ hVs
      (t := t) hK hη hO hg (fun a {M p δ} hM f hfp hf => ?_) hv
    · exact eq_zero_of_iso_unit_base (Iso.refl _) hn θ
    · exact id_unitSheaf_base_ne_zero
    · obtain ⟨iF⟩ := hK
      let ta := ∑ j, t j ≫ s (a j)
      let j₂ : F.obj K₂ ≅ K₂ := F.mapIso i₂ ≪≫ (F.commShiftIso (2 : ℤ)).app K ≪≫
        (shiftFunctor _ (2 : ℤ)).mapIso iF ≪≫ i₂.symm
      have hz (j : J) : (hoPullback (z j)).map (T.map (F.map ta)) = 0 := by
        let e := (V j).mapIso iF ≪≫ hV j
        refine map_eq_zero_of_trivialPointGm (R := T ⋙ hoPullback (z j)) ⟨e⟩
          ⟨F.mapIso i₂ ≪≫ (F.commShiftIso (2 : ℤ)).app K⟩ (κ := e.hom ≫ κ j) (fun N => ?_) hM hfp hf
        refine (congrArg Function.Bijective (funext fun w => ?_)).mp
          ((e.symm.homFromEquiv).bijective.comp (hκ j N))
        simp
      have hta : T.map ta = iK.hom ≫ (∑ j, ev j ≫ (hoPullback (toPoint D)).map (ρ (a j))) ≫
          m.inv := by
        simp [ta, t, hs', Preadditive.comp_sum, Preadditive.sum_comp]
      let τ : unitSheaf D ⟶ (hoPullback (toPoint D)).obj L :=
        iK.inv ≫ T.map iF.inv ≫ T.map (F.map ta) ≫ T.map j₂.hom ≫ m.hom
      refine funext fun j => hρ.1 ((hdet j (fun i => ρ (a i)) τ ?_ fun n => ?_).trans
        (map_zero ρ).symm)
      · simp [τ, pointClassPullback, pullClass, hz]
      · obtain ⟨β⟩ := hb j n
        exact exists_iso_comp_map_comp β iF j₂ iK m hta (eqToIso (hoPullback_obj_unitSheaf _))
          (eqToIso (hoPullback_obj_base (toPoint_ext (b j n ≫ toPoint D) (toPoint (S j n))) L))

end SatakeTheory.Tori

end
