/-
The suspension isomorphism of reduced singular homology.
-/
import Canon.Lemmas.RelativeCohomology.Suspension
import Canon.Lemmas.SingularHomology.ReducedPair
import Canon.Lemmas.SingularHomology.RelativeHomotopy

/-!
# The suspension isomorphism of singular homology

For a well-pointed space `X` the reduced homology of the reduced suspension `Σ X` in degree `n + 1`
is that of `X` in degree `n`.  Let `V` be the neighbourhood of the base point that is contracted by
the deformation of `X`, let `N` be the part of the cylinder `X × [0, 1]` over `V` or near the two
ends, `N₀` its lower part, and `W` the image of `N` in `Σ X`.  Then

`H̃_(n+1)(Σ X) ≅ H_(n+1)(Σ X, W) ≅ H_(n+1)(X × [0, 1], N) ≅ H_n(N, N₀) ≅ H_n(X, V) ≅ H̃_n(X)`,

as `W` and `V` are contractible, the quotient map is a homeomorphism away from the base point, the
cylinder deforms to its bottom, and `(N, N₀)` deforms, up to excision, to its top.

## Main results

* `AlgebraicTopology.relativeHomology.isIso_map_of_isHomeomorph_restrictPreimage`: relative
  homeomorphisms.
* `PointedTopCat.IsWellPointed.nonempty_reducedSingularHomology_suspension_linearEquiv`: the
  suspension isomorphism.
-/

universe u v

open CategoryTheory Limits Set unitInterval

namespace AlgebraicTopology

section Collapse

variable (R : Type v) [CommRing R] {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z]

/-- A map that is a homeomorphism over a set is a quasi-isomorphism over each of its subsets. -/
theorem quasiIso_singularChainMap_restrictPair_of_isHomeomorph (q : C(Y, Z)) {D S : Set Z}
    (hq : IsHomeomorph (D.restrictPreimage q)) (hS : S ⊆ D) {T : Set Y} (hT : T = q ⁻¹' S)
    (hm : MapsTo q T S) : QuasiIso (singularChainMap R (restrictPair q hm)) := by
  subst hT
  let e : ↥(q ⁻¹' D) ≃ₜ ↥D := hq.homeomorph
  have he : ∀ y : D, q (e.symm y : Y) = y := fun y => congrArg Subtype.val (e.apply_symm_apply y)
  let f : ↥(q ⁻¹' S) ≃ₜ ↥S :=
    { toFun := restrictPair q hm
      invFun := fun y => ⟨e.symm ⟨y, hS y.2⟩, by
        rw [mem_preimage, he]
        exact y.2⟩
      left_inv := fun x => Subtype.ext
        (congrArg (fun z : ↥(q ⁻¹' D) => (z : Y)) (e.symm_apply_apply ⟨x, hS x.2⟩) :)
      right_inv := fun y => Subtype.ext (he ⟨y, hS y.2⟩)
      continuous_toFun := (restrictPair q hm).continuous
      continuous_invFun := by fun_prop }
  exact quasiIso_singularChainMap_of_homotopyEquiv R _ f.toHomotopyEquiv fun _ => rfl

/-- **Relative homeomorphisms.** Let `q : Y → Z` be a homeomorphism over the complement of a closed
set `C`, and let `W` be a neighbourhood of `C`. Then `q` induces an isomorphism of the homology of
`Y` relative to the preimage of `W` with that of `Z` relative to `W`. -/
theorem relativeHomology.isIso_map_of_isHomeomorph_restrictPreimage (q : C(Y, Z)) {C W : Set Z}
    (hC : IsClosed C) (hCW : C ⊆ interior W) (hq : IsHomeomorph (Cᶜ.restrictPreimage q)) {N : Set Y}
    (hN : q ⁻¹' W = N) (hm : MapsTo q N W) (n : ℕ) :
    IsIso (relativeHomology.map R q (subset_univ N) (subset_univ W) (mapsTo_univ _ _) hm n) := by
  subst hN
  have hZ : W \ C ⊆ Cᶜ := fun _ h => h.2
  have hY : q ⁻¹' (W \ C) ⊆ q ⁻¹' Cᶜ := preimage_mono hZ
  have mZ : MapsTo (ContinuousMap.id Z) (W \ C) W := fun _ h => h.1
  have mY : MapsTo (ContinuousMap.id Y) (q ⁻¹' (W \ C)) (q ⁻¹' W) := fun _ h => mZ h
  have i1 : IsIso (relativeHomology.map R (ContinuousMap.id Z) hZ (subset_univ W) (mapsTo_univ _ _)
      mZ n) :=
    relativeHomology.isIso_map_excision' R (subset_univ W) hZ (compl_eq_univ_sdiff C) rfl
      isOpen_interior (fun _ h => hCW (hC.closure_eq ▸ h.1)) (fun _ h => interior_subset h.1) _ _ n
  have i2 : IsIso (relativeHomology.map R (ContinuousMap.id Y) hY (subset_univ (q ⁻¹' W))
      (mapsTo_univ _ _) mY n) := by
    refine relativeHomology.isIso_map_excision' R (subset_univ _) hY (Z := q ⁻¹' C)
      (O := q ⁻¹' interior W) (compl_eq_univ_sdiff _) rfl (isOpen_interior.preimage q.continuous)
      ?_ ?_ _ _ n
    · rw [(hC.preimage q.continuous).closure_eq]
      exact fun _ h => hCW h.1
    · exact inter_subset_left.trans (preimage_mono interior_subset)
  have i3 : IsIso (relativeHomology.map R q hY hZ (mapsTo_preimage q _) (mapsTo_preimage q _) n) :=
    relativeHomology.isIso_map_of_quasiIso R q hY hZ _ _
      (quasiIso_singularChainMap_restrictPair_of_isHomeomorph R q hq subset_rfl rfl _)
      (quasiIso_singularChainMap_restrictPair_of_isHomeomorph R q hq hZ rfl _) n
  exact IsIso.of_isIso_fac_left ((relativeHomology.map_comp R (ContinuousMap.id Y) q hY
    (subset_univ _) (subset_univ W) _ mY _ hm n).symm.trans (relativeHomology.map_comp R q
      (ContinuousMap.id Z) hY hZ (subset_univ W) _ (mapsTo_preimage q _) (mapsTo_univ _ _) mZ n))

end Collapse

/-- A subset that a deformation carries into itself and finally to one of its points is
contractible. -/
theorem contractibleSpace_of_deformation {X : Type u} [TopologicalSpace X] {x₀ : X} {V : Set X}
    (h : C(I × X, X)) (h0 : ∀ x, h (0, x) = x) (hV : x₀ ∈ V) (hVV : ∀ t, ∀ x ∈ V, h (t, x) ∈ V)
    (h1 : ∀ x ∈ V, h (1, x) = x₀) : ContractibleSpace V :=
  (contractible_iff_id_nullhomotopic V).2 ⟨⟨x₀, hV⟩, ⟨{
    toFun := fun z => ⟨h (z.1, z.2), hVV z.1 _ z.2.2⟩
    continuous_toFun := by fun_prop
    map_zero_left := fun x => Subtype.ext (h0 x)
    map_one_left := fun x => Subtype.ext (h1 x x.2) }⟩⟩

section Cylinder

variable (R : Type v) [CommRing R] {X : Type} [TopologicalSpace X] (V : Set X)

/-- The homology of the cylinder relative to its lower part vanishes: the cylinder deforms to its
bottom. -/
theorem relativeHomology.isZero_cylinderLower (n : ℕ) :
    IsZero (relativeHomology R univ (cylinderLower V) (subset_univ _) n) := by
  let b : C(X, X × I) := ⟨fun x => (x, 0), by fun_prop⟩
  have hb : MapsTo b univ (cylinderLower V) := fun _ _ => Or.inr (by simp [b])
  have hid : MapsTo (ContinuousMap.id (X × I)) (cylinderLower V) (cylinderLower V) := fun _ h => h
  have key := relativeHomology.map_eq_of_homotopy R (f := ContinuousMap.id (X × I))
    (g := b.comp ContinuousMap.fst) hid (fun _ _ => hb (mem_univ _))
    ⟨fun z => (z.1.1, σ z.2 * z.1.2), by fun_prop⟩ (fun p => by simp) (fun p => by simp [b]) (by
      rintro ⟨x, t⟩ (h | h) s
      · exact Or.inl h
      · exact Or.inr (lt_of_le_of_lt (mul_le_of_le_one_left t.2.1 (σ s).2.2) h)) n
  rw [relativeHomology.map_id, relativeHomology.map_comp R ContinuousMap.fst b (subset_univ _)
    (subset_univ univ) (subset_univ _) (mapsTo_univ _ _) (mapsTo_univ _ _) (mapsTo_univ _ _) hb n]
    at key
  have hz : IsZero (relativeHomology R (univ : Set X) univ (subset_univ univ) n) :=
    relativeHomology.isZero_of_subset R _ subset_rfl n
  rw [IsZero.iff_id_eq_zero]
  exact key.trans (by rw [hz.eq_zero_of_tgt (relativeHomology.map R _ _ _ _ _ _), zero_comp])

/-- The part of a cylinder over a set near the top deforms to the top. -/
def topHomotopyEquiv (S : Set X) :
    ContinuousMap.HomotopyEquiv S {p : X × I | p.1 ∈ S ∧ 2 / 3 < (p.2 : ℝ)} where
  toFun := ⟨fun x => ⟨(x, 1), x.2, by norm_num⟩, by fun_prop⟩
  invFun := ⟨fun p => ⟨p.1.1, p.2.1⟩, by fun_prop⟩
  left_inv := ContinuousMap.Homotopic.refl _
  right_inv := ⟨{
    toFun := fun z => ⟨(z.2.1.1, σ (z.1 * σ z.2.1.2)), z.2.2.1, z.2.2.2.trans_le (by
      have := mul_le_of_le_one_left (σ z.2.1.2).2.1 z.1.2.2
      simp only [coe_symm_eq, Icc.coe_mul] at this ⊢
      linarith)⟩
    continuous_toFun := by fun_prop
    map_zero_left := fun p => Subtype.ext (Prod.ext rfl (by simp))
    map_one_left := fun p => Subtype.ext (Prod.ext rfl (by simp)) }⟩

variable {V} in
/-- **The top of the cylinder.** The inclusion of a space, relative to an open subset, as the top of
the cylinder induces an isomorphism onto the homology of the part near the ends relative to the
lower part. -/
theorem relativeHomology.isIso_map_top (hV : IsOpen V) (i : C(X, X × I)) (hi : ∀ x, i x = (x, 1))
    (hu : MapsTo i univ (cylinderEnds V)) (hm : MapsTo i V (cylinderLower V)) (n : ℕ) :
    IsIso (relativeHomology.map R i (subset_univ V) (cylinderLower_subset_cylinderEnds V) hu hm
      n) := by
  let M : Set X → Set (X × I) := fun S => {p | p.1 ∈ S ∧ 2 / 3 < (p.2 : ℝ)}
  have hM : M V ⊆ M univ := fun _ h => ⟨mem_univ _, h.2⟩
  have hi' : ∀ S, MapsTo i S (M S) := fun S x hx => by
    rw [hi]
    exact ⟨hx, by norm_num⟩
  have hq : ∀ S, QuasiIso (singularChainMap R (restrictPair i (hi' S))) := fun S =>
    quasiIso_singularChainMap_of_homotopyEquiv R _ (topHomotopyEquiv S) fun x =>
      Subtype.ext (hi x).symm
  have i1 : IsIso (relativeHomology.map R i (subset_univ V) hM (hi' univ) (hi' V) n) :=
    relativeHomology.isIso_map_of_quasiIso R i _ _ _ _ (hq univ) (hq V) n
  have m1 : MapsTo (ContinuousMap.id (X × I)) (M univ) (cylinderEnds V) :=
    fun _ h => Or.inr (Or.inr h.2)
  have m2 : MapsTo (ContinuousMap.id (X × I)) (M V) (cylinderLower V) := fun _ h => Or.inl h.1
  have hZ : IsClosed {p : X × I | (p.2 : ℝ) ≤ 2 / 3} :=
    isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const
  have i2 : IsIso (relativeHomology.map R (ContinuousMap.id (X × I)) hM
      (cylinderLower_subset_cylinderEnds V) m1 m2 n) := by
    refine relativeHomology.isIso_map_excision' R (cylinderLower_subset_cylinderEnds V) hM
      (Z := {p | (p.2 : ℝ) ≤ 2 / 3}) ?_ ?_ (isOpen_cylinderLower hV) ?_ inter_subset_left _ _ n
    · ext p
      exact ⟨fun h => ⟨m1 h, not_le.2 h.2⟩, fun h => ⟨mem_univ _, not_le.1 h.2⟩⟩
    · ext p
      exact ⟨fun h => ⟨m2 h, not_le.2 h.2⟩, fun h =>
        ⟨h.1.resolve_right fun h' => h.2 (h'.le.trans (by norm_num)), not_le.1 h.2⟩⟩
    · rw [hZ.closure_eq]
      rintro p ⟨h, h' | h' | h'⟩
      exacts [Or.inl h', Or.inr h', absurd h (not_le.2 h')]
  have key := relativeHomology.map_comp R i (ContinuousMap.id (X × I)) (subset_univ V) hM
    (cylinderLower_subset_cylinderEnds V) (hi' univ) (hi' V) m1 m2 n
  have : IsIso (relativeHomology.map R ((ContinuousMap.id (X × I)).comp i) (subset_univ V)
      (cylinderLower_subset_cylinderEnds V) (m1.comp (hi' univ)) (m2.comp (hi' V)) n) := by
    rw [key]
    infer_instance
  exact this

end Cylinder

end AlgebraicTopology

namespace PointedTopCat

open AlgebraicTopology TopCat

/-- **The suspension isomorphism.** The reduced homology of the reduced suspension of a well-pointed
space is that of the space, one degree lower. -/
theorem IsWellPointed.nonempty_reducedSingularHomology_suspension_linearEquiv (R : Type)
    [CommRing R] {X : PointedTopCat.{0}} (hX : X.IsWellPointed) (n : ℕ) :
    Nonempty (reducedSingularHomology R (PointedTopCat.suspension.obj X).right (n + 1) ≃ₗ[R]
      reducedSingularHomology R X.right n) := by
  obtain ⟨hcl, V, h, hVo, hV, h0, hpt, hVV, h1⟩ := hX
  obtain ⟨K, hK0, -, hKV, hK1⟩ := exists_suspension_deformation X h h0 hpt hVV h1
  have hW := pt_mem_suspensionEnds X hV
  have := contractibleSpace_of_deformation h h0 hV hVV h1
  have := contractibleSpace_of_deformation K hK0 hW hKV hK1
  let Z := (PointedTopCat.suspension.obj X).right
  let q : C(X.right × I, Z) := ⟨fun p => Quot.mk _ p, continuous_quot_mk⟩
  have hq := mk_mem_suspensionEnds_iff X hV
  obtain ⟨e₁⟩ := relativeHomology.nonempty_reducedSingularHomology_linearEquiv R
    (subset_univ (suspensionEnds X V)) (n + 1)
  have i₂ := relativeHomology.isIso_map_of_isHomeomorph_restrictPreimage R q
    (W := suspensionEnds X V) (N := cylinderEnds V) (isClosed_singleton_suspension_pt X hcl)
    (singleton_subset_iff.2 ((isOpen_suspensionEnds X hVo hV).interior_eq.symm ▸ hW))
    (isHomeomorph_restrictPreimage_suspension X hcl) (Set.ext hq) (fun p => (hq p).2) (n + 1)
  have i₃ := relativeHomology.isIso_tripleBoundary R univ (cylinderEnds V) (cylinderLower V)
    (subset_univ _) (cylinderLower_subset_cylinderEnds V)
    (relativeHomology.isZero_cylinderLower R V) n
  have i₄ := relativeHomology.isIso_map_top R hVo ⟨fun x => (x, 1), by fun_prop⟩ (fun _ => rfl)
    (fun _ _ => Or.inr (Or.inr (by norm_num))) (fun _ h => Or.inl h) n
  obtain ⟨e₅⟩ := relativeHomology.nonempty_reducedSingularHomology_linearEquiv R (subset_univ V) n
  let f₁ := reducedSingularHomologyLinearEquivOfHomeomorph R (Homeomorph.Set.univ Z) (n + 1)
  let f₅ := reducedSingularHomologyLinearEquivOfHomeomorph R (Homeomorph.Set.univ X.right) n
  exact ⟨f₁.symm.trans (e₁.trans (((@asIso _ _ _ _ _ i₂).symm ≪≫ @asIso _ _ _ _ _ i₃ ≪≫
    (@asIso _ _ _ _ _ i₄).symm).toLinearEquiv.trans (e₅.symm.trans f₅)))⟩

end PointedTopCat
