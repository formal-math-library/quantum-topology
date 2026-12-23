import Canon.Lemmas.StatementNotions.GromovWitten.ContractedComponents
import Canon.Lemmas.StatementNotions.GromovWitten.EndComponent
import Canon.Lemmas.StatementNotions.GromovWitten.FamilyIsomorphism
import Canon.Lemmas.StatementNotions.GromovWitten.SimplePole
import Canon.Lemmas.StatementNotions.GromovWitten.SplitFunctions
import Canon.Lemmas.StatementNotions.GromovWitten.StableFamily
import Canon.Lemmas.StatementNotions.GromovWitten.StableMapCurve
import Canon.Lemmas.StatementNotions.GromovWitten.TailAutomorphisms
import Canon.Lemmas.StatementNotions.GromovWitten.TailPole
import Canon.Lemmas.StatementNotions.GromovWitten.TailSection

/-!
# Stable maps of genus zero and degree one

A stable map of genus zero and degree one to the line is an isomorphism. Otherwise the curve has a
component at an end that the map contracts. As the genus is zero, there is a function with one
simple pole on this component, so the component is a line and has infinitely many automorphisms
that fix the rest of the curve.

## Main results

* `StatementNotions.GromovWitten.exists_hom_of_pole`: the map to the line that a function with a pole
  gives.
* `StatementNotions.GromovWitten.IsStableMap.isIso`: a stable map of genus zero and degree one is an
  isomorphism.
* `StatementNotions.GromovWitten.IsStableFamily.isIso`: a family of such maps is trivial.
-/

open CategoryTheory AlgebraicGeometry TopologicalSpace GromovWitten
open ClassicalLanglands (restrictFun restrictFun_restrictFun)

universe u

namespace StatementNotions.GromovWitten

/-- A function is a unit on the open part where it is invertible. -/
theorem isUnit_restrictFun {X : Scheme.{u}} {U T : X.Opens} (f : Γ(X, U)) (hT : T ≤ U)
    (h : T ≤ X.basicOpen f) : IsUnit (restrictFun hT f) := by
  have h1 := (X.toRingedSpace.isUnit_res_basicOpen f).map (restrictFun h)
  have h2 : restrictFun h (restrictFun (X.basicOpen_le f) f) = restrictFun hT f :=
    restrictFun_restrictFun _ _ _
  exact h2 ▸ h1

/-- The restriction of a function to a smaller open is invertible where the function is. -/
theorem basicOpen_restrictFun {X : Scheme.{u}} {U T : X.Opens} (f : Γ(X, U)) (hT : T ≤ U) :
    X.basicOpen (restrictFun hT f) = T ⊓ X.basicOpen f :=
  X.basicOpen_res f (homOfLE hT).op

/-- A function with a pole is a map to the line: `t` vanishes where the function `b` is not defined,
and `b + 1 / t` is defined there. -/
theorem exists_hom_of_pole {k : Type} [Field k] {X : Scheme.{0}} (s : X ⟶ Spec (.of k))
    {V W : X.Opens} (hVW : V ⊔ W = ⊤) {t a : Γ(X, V)} {b : Γ(X, W)} (ht : X.basicOpen t = V ⊓ W)
    (hab : restrictFun (inf_le_left : V ⊓ W ≤ V) t * (restrictFun inf_le_left a -
      restrictFun (inf_le_right : V ⊓ W ≤ W) b) = 1) :
    ∃ ζ : X ⟶ (projectiveLine k).left, ζ ≫ (projectiveLine k).hom = s ∧
      ζ ⁻¹ᵁ standardChart k 0 = W ∧
      ζ ⁻¹ᵁ standardChart k 1 = X.basicOpen (t * a - 1) ⊔ X.basicOpen b ∧
      ∀ h : X.basicOpen (t * a - 1) ≤ ζ ⁻¹ᵁ standardChart k 1,
        restrictFun (X.basicOpen_le (t * a - 1)) t =
          ζ.appLE (standardChart k 1) _ h (coordinateRatio k 1 0) *
            restrictFun (X.basicOpen_le (t * a - 1)) (t * a - 1) := by
  let u : Γ(X, V) := t * a - 1
  let V₁ := X.basicOpen u
  have hV₁ : V₁ ≤ V := X.basicOpen_le u
  let B := X.basicOpen b
  have hB : B ≤ W := X.basicOpen_le b
  -- on the common part `b * t = u`
  have hbt {T : X.Opens} (hT : T ≤ V) (hT' : T ≤ W) :
      restrictFun hT' b * restrictFun hT t = restrictFun hT u := by
    have h := congrArg (restrictFun (le_inf hT hT')) hab
    simp only [map_mul, map_sub, restrictFun_restrictFun, map_one] at h
    simp only [u, map_mul, map_sub, map_one]
    linear_combination -h
  obtain ⟨u', hu⟩ := (isUnit_restrictFun u hV₁ le_rfl).exists_right_inv
  obtain ⟨b', hb⟩ := (isUnit_restrictFun b hB le_rfl).exists_right_inv
  obtain ⟨w, hw₁, hw₂⟩ := exists_glued_function (restrictFun hV₁ t * u') b' (by
    have h1 := congrArg (restrictFun (inf_le_left : V₁ ⊓ B ≤ V₁)) hu
    have h2 := congrArg (restrictFun (inf_le_right : V₁ ⊓ B ≤ B)) hb
    have h3 := hbt (inf_le_left.trans hV₁ : V₁ ⊓ B ≤ V) (inf_le_right.trans hB)
    simp only [map_mul, restrictFun_restrictFun, map_one] at h1 h2 ⊢
    rw [← h3] at h1
    linear_combination restrictFun inf_le_right b' * h1 -
      restrictFun (inf_le_left.trans hV₁ : V₁ ⊓ B ≤ V) t * restrictFun inf_le_left u' * h2)
  have hBW : B = W ⊓ (V₁ ⊔ B) := by
    refine le_antisymm (le_inf hB le_sup_right) fun x ⟨hxW, hx⟩ => hx.elim (fun hx => ?_) id
    have h := hbt (inf_le_left.trans hV₁ : V₁ ⊓ W ≤ V) inf_le_right
    have h1 := (isUnit_restrictFun u (inf_le_left.trans hV₁ : V₁ ⊓ W ≤ V) inf_le_left)
    rw [← h] at h1
    have h2 := X.basicOpen_of_isUnit (isUnit_of_mul_isUnit_left h1)
    rw [basicOpen_restrictFun] at h2
    exact (h2.ge ⟨hx, hxW⟩).2
  have hbw : restrictFun (inf_le_left : W ⊓ (V₁ ⊔ B) ≤ W) b *
      restrictFun (inf_le_right : W ⊓ (V₁ ⊔ B) ≤ V₁ ⊔ B) w = 1 := by
    have h := congrArg (restrictFun hBW.ge) hb
    rw [← hw₂] at h
    simpa only [map_mul, restrictFun_restrictFun, map_one] using h
  have hcov : W ⊔ (V₁ ⊔ B) = ⊤ := top_le_iff.1 fun x _ => by
    obtain hx | hx := hVW.ge (Set.mem_univ x)
    · have h1 : t * a + -u = 1 := by ring
      have h2 := X.basicOpen_add_le (t * a) (-u)
      rw [h1, X.basicOpen_of_isUnit isUnit_one, ← neg_one_mul u, X.basicOpen_mul, X.basicOpen_mul,
        ht] at h2
      exact (h2 hx).elim (fun h => .inl h.1.2) fun h => .inr (.inl h.2)
    · exact .inl hx
  have hw : X.basicOpen w = W ⊓ (V₁ ⊔ B) := by
    refine le_antisymm (fun x hx => ?_) ?_
    · have hxN := X.basicOpen_le w hx
      refine ⟨hxN.elim (fun h => ?_) fun h => hB h, hxN⟩
      have h1 : x ∈ X.basicOpen (restrictFun le_sup_left w * restrictFun hV₁ u) := by
        rw [X.basicOpen_mul, basicOpen_restrictFun, basicOpen_restrictFun]
        exact ⟨⟨h, hx⟩, h, h⟩
      rw [hw₁, mul_assoc, mul_comm u', hu, mul_one, basicOpen_restrictFun, ht] at h1
      exact h1.2.2
    · have h := X.basicOpen_of_isUnit (IsUnit.of_mul_eq_one_right _ hbw)
      rw [basicOpen_restrictFun] at h
      exact inf_eq_left.1 h
  obtain ⟨ζ, h₀, h₁, hζ, -, hζw⟩ := exists_hom_of_mul_eq_one s hcov b w hBW hw hbw
  refine ⟨ζ, hζ, h₀, h₁, fun h => ?_⟩
  have h2 : ζ.appLE (standardChart k 1) V₁ h (coordinateRatio k 1 0) =
      restrictFun le_sup_left w := by
    rw [← hζw]
    exact (ConcreteCategory.congr_hom
      (ζ.appLE_map h₁.ge (homOfLE (le_sup_left : V₁ ≤ V₁ ⊔ B)).op) _).symm
  rw [h2, hw₁, mul_assoc, mul_comm u', hu, mul_one]

/-- **A stable map of genus zero and degree one to the line is an isomorphism.** -/
theorem IsStableMap.isIso {C : Scheme.{0}} {φ : C ⟶ (projectiveLine ℂ).left}
    (h : IsStableMap φ 0 1) : IsIso φ := by
  have := h.isProper
  have := h.connectedSpace
  have := h.isReduced
  have : IsProper φ := .of_comp φ (projectiveLine ℂ).hom
  have : IsLocallyNoetherian C :=
    LocallyOfFiniteType.isLocallyNoetherian (φ ≫ (projectiveLine ℂ).hom)
  have : CompactSpace C :=
    QuasiCompact.compactSpace_of_compactSpace (φ ≫ (projectiveLine ℂ).hom)
  have : IsNoetherian C := {}
  obtain ⟨η, hη⟩ := exists_isGenericPoint_projectiveLine
  have h1 := h.degree η hη
  obtain ⟨C₀, hC₀, ⟨x₀, -, hx₀⟩, hC⟩ :=
    exists_dominant_component φ h.topologicalKrullDim_le hη h1
  obtain rfl | hne := eq_or_ne C₀ Set.univ
  · have : IrreducibleSpace C := (irreducibleSpace_def C).2 hC₀.1
    have : IsIntegral C := isIntegral_of_irreducibleSpace_of_isReduced C
    exact isIso_of_finrank_eq_one φ hη h.topologicalKrullDim_le ⟨x₀, hx₀⟩ h1
  have hfin : (irreducibleComponents C).Finite := NoetherianSpace.finite_irreducibleComponents
  obtain ⟨E, hE, hE₀, hconn⟩ := exists_isConnected_sUnion_sdiff hfin hC₀ hne
  obtain ⟨p, -, hp⟩ := hC E hE hE₀
  have hEcl := isClosed_of_mem_irreducibleComponents E hE
  set Z := ⋃₀ (irreducibleComponents C \ {E})
  have hZcl (D) (hD : D ∈ irreducibleComponents C \ {E}) : IsClosed D :=
    isClosed_of_mem_irreducibleComponents D hD.1
  have hZfin := hfin.subset (Set.sdiff_subset (t := {E}))
  have hZ : IsClosed Z := by
    rw [show Z = ⋃ D ∈ irreducibleComponents C \ {E}, D from Set.sUnion_eq_biUnion]
    exact hZfin.isClosed_biUnion hZcl
  have hcov : Z ∪ E = Set.univ := by
    rw [← Set.sUnion_singleton E, ← Set.sUnion_union, Set.sdiff_union_of_subset
      (Set.singleton_subset_iff.2 hE), sUnion_irreducibleComponents]
  have hZne : Z ≠ Set.univ := fun hZ => by
    obtain ⟨D, hD, hED⟩ := isIrreducible_iff_sUnion_isClosed.1 hE.1 hZfin.toFinset
      (fun D hD => hZcl D (hZfin.mem_toFinset.1 hD))
      (by rw [hZfin.coe_toFinset]; exact hZ.ge.trans' (Set.subset_univ E))
    have hD := hZfin.mem_toFinset.1 hD
    exact hD.2 ((hE.2 hD.1.1 hED).antisymm hED)
  obtain ⟨y, -, hyZ, hyE⟩ := isPreconnected_closed_iff.1 isPreconnected_univ Z E hZ hEcl hcov.ge
    (by simpa using hconn.nonempty) (by simpa using hE.1.nonempty)
  have : Nontrivial C := by
    obtain ⟨x, hx⟩ := (Set.ne_univ_iff_exists_notMem Z).1 hZne
    exact ⟨x, y, fun h => hx (h ▸ hyZ)⟩
  obtain ⟨V, W, q, t, a, b, hV, hVZ, hqV, hW, hVW, ht, hab, hb, hS⟩ :=
    exists_pole (φ ≫ (projectiveLine ℂ).hom) h.topologicalKrullDim_le h.exists_sub_eq hZ hconn hZne
  have hqZ : q ∉ Z := Set.disjoint_left.1 hVZ hqV
  have hqW (y) : y ∈ W ↔ y ≠ q := Set.ext_iff.1 hW y
  obtain ⟨ζ, hζ, h₀, h₁, hζt⟩ := exists_hom_of_pole (φ ≫ (projectiveLine ℂ).hom) hVW ht hab
  obtain ⟨e, he, hEe⟩ := exists_section_of_pole h.topologicalKrullDim_le ζ hζ hV hqV
    (isOpen_compl_iff.1 (hW ▸ W.2)) (fun y => (SetLike.ext_iff.1 h₀ y).trans (hqW y))
    (fun h => (hqW q).1 (ht.le h).2 rfl) (h₁ ▸ le_sup_left) (hζt _) hS hEcl hE.1
    ((hcov.ge (Set.mem_univ q)).resolve_left hqZ) ⟨y, hyE, fun h => hqZ (h ▸ hyZ)⟩
  have := infinite_automorphisms_of_section φ ζ e hζ he hZ (by rw [hEe, hcov])
    (fun z hz hzζ => (h₁.le hzζ).elim
      (fun h => Set.disjoint_left.1 hVZ (C.basicOpen_le _ h) hz) (hb z hz))
    (fun y => hp _ (hEe ▸ Set.mem_range_self y))
  exact (this.not_finite h.finite_automorphisms).elim

/-- **A family of stable maps of genus zero and degree one is trivial**: it is the product of the
line with the base. So the moduli space is a point. -/
theorem IsStableFamily.isIso {A : Type} [CommRing A] [Algebra ℂ A] {C : Scheme.{0}}
    {π : C ⟶ Spec (.of A)} {f : C ⟶ (projectiveLine ℂ).left} (h : IsStableFamily π f 0 1) :
    IsIso (Limits.pullback.lift f π h.comp_hom) :=
  h.isIso_lift fun p => (h.isStableMap p).isIso

end StatementNotions.GromovWitten
