/-
Marked lattice vertices: their members and the shared elements of their ends.
-/
import Canon.Lemmas.LowDimensionalTopology.GraphSystems.VertexMembers
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.LatticeIsos
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.NoNormalCyclic

/-!
# Members at lattice vertices

A lattice vertex is marked when its ends mark the stabilisers of the cusps of a certificate for
the kernel of the parity.  A complete list of isomorphisms of two lattice vertices, with their
actions on ends and mirrors, is a member list in which a place is an isomorphism up to an inner
automorphism.  A lattice vertex and a fibred vertex have the empty list, and two ends of a
lattice vertex share no even element but the identity.

## Main definitions

* `LowDimensionalTopology.LatticeData.latticeMembers`, `LowDimensionalTopology.LatticeData.latticeLies`.

## Main results

* `LowDimensionalTopology.LatticeData.IsCertificate.isMemberList`,
  `LowDimensionalTopology.LatticeData.IsCertificate.not_keepsParity_fibred`.
* `LowDimensionalTopology.LatticeData.IsCertificate.eq_one_of_mem_two_ends`.
* `LowDimensionalTopology.LatticeData.IsCertificate.exists_isConj_nearList_of_involution`: every involution
  is conjugate to one of finitely many listed elements.
-/

open Real Hyperbolic Hyperbolic.HalfSpaceModel Hyperbolic.HyperboloidCoord
open LowDimensionalTopology.GraphSystems LowDimensionalTopology.AffineGluing

noncomputable section

namespace LowDimensionalTopology

universe u

/-- A future timelike vector lies on the ray of a point. -/
theorem exists_hyperboloid_eq_smul {v : (ℝ × EuclideanSpace ℝ (Fin 3))} (hv : 0 < lorentzProd v v)
    (hv1 : 0 < v.1) :
    ∃ (x : HalfSpaceModel 2) (c : ℝ), 0 < c ∧ hyperboloid x = c • v := by
  set c := (√(lorentzProd v v))⁻¹ with hc
  set w : (ℝ × EuclideanSpace ℝ (Fin 3)) := c • v with hw
  have hcpos : 0 < c := inv_pos.2 (sqrt_pos.2 hv)
  have hw1 : 0 < w.1 := mul_pos hcpos hv1
  have hww : lorentzProd w w = 1 := by
    simp only [hw, map_smul, LinearMap.smul_apply, smul_eq_mul]
    have hs : 0 < √(lorentzProd v v) := sqrt_pos.2 hv
    rw [hc]
    field_simp
    rw [sq_sqrt hv.le]
  obtain ⟨x, hx⟩ := coord_surjective w.2
  refine ⟨x, c, hcpos, Prod.ext ?_ hx⟩
  show time (coord x) = w.1
  rw [hx, time, sqrt_eq_iff_eq_sq (by positivity) hw1.le]
  rw [lorentzProd_apply, real_inner_self_eq_norm_sq] at hww
  linarith

/-- A timelike vector is future when its product with a future null vector is positive. -/
theorem fst_pos_of_timelike {v n : (ℝ × EuclideanSpace ℝ (Fin 3))} (hn : IsFutureNull n)
    (hv : 0 < lorentzProd v v)
    (hvn : 0 < lorentzProd v n) : 0 < v.1 := by
  rw [lorentzProd_apply, real_inner_self_eq_norm_sq] at hv
  rw [lorentzProd_apply] at hvn
  have h1 : -inner ℝ v.2 n.2 ≤ ‖v.2‖ * n.1 := by
    rw [← hn.norm_eq]
    exact (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
  by_contra hle
  rw [not_lt] at hle
  nlinarith [hn.2, norm_nonneg v.2]

/-- An isometry that fixes a vector over a point fixes the point. -/
theorem apply_eq_of_linearRep_smul {g : HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2} {x : HalfSpaceModel 2}
    {c : ℝ} {v : (ℝ × EuclideanSpace ℝ (Fin 3))}
    (hx : hyperboloid x = c • v) (hv : linearRep g v = v) : g x = x := by
  have hxa : hyperboloid (g x) = hyperboloid x := by
    rw [← linearRep_hyperboloid, hx, map_smul, hv]
  refine dist_eq_zero.1 (cosh_injOn dist_nonneg (le_refl (0 : ℝ)) ?_)
  rw [cosh_zero, ← lorentzProd_hyperboloid, hxa, lorentzProd_hyperboloid, dist_self, cosh_zero]

namespace LatticeData

variable {G G' : Type u} {J J' : Type*} [Group G] [Group G'] {D : LatticeData G J}
  {D' : LatticeData G' J'} {ρ : G →* (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2)}
  {ρ' : G' →* (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2)}

/-- The members of a list of isomorphisms: their actions on the ends and on the mirrors. -/
def latticeMembers {n : ℕ} (data : Fin n → EndData) (mir : Fin n → List (ℕ × ℕ)) : List Member :=
  List.ofFn fun i => (constFamily (data i), mir i)

/-- An isomorphism lies at a place when it is the listed one there up to an inner automorphism. -/
def latticeLies {n : ℕ} (e : Fin n → G ≃* G') (i : ℕ) (ψ : G ≃* G') : Prop :=
  ∃ (h : i < n) (x : G'), ∀ g, ψ g = x * e ⟨i, h⟩ g * x⁻¹

/-- Keeping the parity is keeping its kernel. -/
theorem keepsParity_iff {X : MarkedVertex G} {X' : MarkedVertex G'} {ψ : G ≃* G'} :
    KeepsParity X X' ψ ↔ X.parity.ker.map ψ.toMonoidHom = X'.parity.ker := by
  constructor
  · intro h
    ext y
    obtain ⟨g, rfl⟩ := ψ.surjective y
    show ψ.toMonoidHom g ∈ _ ↔ ψ g ∈ _
    rw [Subgroup.mem_map_iff_mem (f := ψ.toMonoidHom) ψ.injective, MonoidHom.mem_ker,
      MonoidHom.mem_ker, h]
  · intro h g
    have hiff : X'.parity (ψ g) = 1 ↔ X.parity g = 1 := by
      rw [← MonoidHom.mem_ker, ← MonoidHom.mem_ker, ← h]
      exact Subgroup.mem_map_iff_mem (f := ψ.toMonoidHom) ψ.injective
    have key : ∀ a b : Multiplicative (ZMod 2), (a = 1 ↔ b = 1) → a = b := by decide
    exact key _ _ hiff

namespace IsCertificate

variable {X : MarkedVertex G} {X' : MarkedVertex G'}

/-- **An even element in two ends is the identity.** -/
theorem eq_one_of_mem_two_ends [Finite J] (h : D.IsCertificate ρ X.parity.ker)
    [X.parity.ker.FiniteIndex] (htf : ∀ g ∈ X.parity.ker, IsOfFinOrder g → g = 1)
    (hm : D.Marks X.ends X.mark) {e e' : ℕ} (he : e ∈ X.ends) (he' : e' ∈ X.ends) {g a : G}
    (hne : e = e' → g ∉ (X.mark e).range) (ha : a ∈ (X.mark e).range)
    (ha' : g⁻¹ * a * g ∈ (X.mark e').range) (hpar : X.parity a = 1) : a = 1 := by
  obtain ⟨i, x₀, hx⟩ := hm.exists_cusp e he
  obtain ⟨j, x₁, hx'⟩ := hm.exists_cusp e' he'
  rw [hx] at ha
  rw [hx'] at ha'
  set g' := x₀⁻¹ * g * x₁ with hg'
  set a' := x₀⁻¹ * a * x₀ with hda
  suffices key : a' = 1 by
    rw [show a = x₀ * a' * x₀⁻¹ by rw [hda]; group, key]
    group
  have hpar' : X.parity a' = 1 := by simp [hda, hpar]
  have hfix : linearRep (ρ a') (D.null i) = D.null i := h.linearRep_null_of_mem ha
  have hfix' : linearRep (ρ a') (D.nullAt ρ j g') = D.nullAt ρ j g' := by
    have h1 := h.linearRep_null_of_mem ha'
    rw [nullAt]
    nth_rw 2 [← h1]
    rw [← mul_apply_eq_comp, ← map_mul, ← map_mul, ← mul_apply_eq_comp, ← map_mul, ← map_mul,
      show g' * (x₁⁻¹ * (g⁻¹ * a * g) * x₁) = a' * g' by rw [hg', hda]; group]
  have hne0 : lorentzProd (D.null i) (D.nullAt ρ j g') ≠ 0 := fun h0 => by
    obtain ⟨hij, hg⟩ := h.eq_of_orthogonal h0
    subst hij
    have hee := hm.eq_of_cusp he he' hx hx'
    subst hee
    refine hne rfl ((hx g).2 ?_)
    have hn : x₀⁻¹ * x₁ ∈ D.stab i := h.mem_stab_of_normalizes fun z => by
      have := (hx (x₁ * z * x₁⁻¹)).symm.trans (hx' (x₁ * z * x₁⁻¹))
      rw [show x₁⁻¹ * (x₁ * z * x₁⁻¹) * x₁ = z by group] at this
      rw [← this]
      group
    have := (D.stab i).mul_mem hg ((D.stab i).inv_mem hn)
    rw [hg'] at this
    simpa [mul_assoc] using this
  set n := D.null i with hn
  set m := D.nullAt ρ j g' with hm'
  have hnm : 0 < lorentzProd n m := by
    refine lt_of_le_of_ne ?_ (Ne.symm hne0)
    rw [lorentzProd_apply, ← (h.isFutureNull _).norm_eq, ← (h.nullAt_isFutureNull _ g').norm_eq,
      sub_nonneg]
    exact real_inner_le_norm _ _
  have hvv : 0 < lorentzProd (n + m) (n + m) := by
    have e1 : lorentzProd n n = 0 := (h.isFutureNull _).1
    have e2 : lorentzProd m m = 0 := (h.nullAt_isFutureNull _ g').1
    simp only [map_add, LinearMap.add_apply, e1, e2, lorentzProd_comm m n]
    linarith
  obtain ⟨x, c, -, hx⟩ := exists_hyperboloid_eq_smul hvv
    (add_pos (h.isFutureNull _).2 (h.nullAt_isFutureNull _ g').2)
  have hd : ρ a' x = x := apply_eq_of_linearRep_smul hx (by rw [map_add, hfix, hfix'])
  have h1 : ρ a' = 1 :=
    (h.isTorsionFreeLattice htf).free _ (Subgroup.mem_map_of_mem _ hpar') x hd
  exact h.injective (h1.trans (map_one ρ).symm)

/-- Translated horoballs that meet have one null vector. -/
theorem nullAt_eq_of_meet {K : Subgroup G} (h : D.IsCertificate ρ K) {i j : J} {g g' : G}
    (hmeet : (horoball (D.nullAt ρ i g) ∩ horoball (D.nullAt ρ j g')).Nonempty) :
    D.nullAt ρ i g = D.nullAt ρ j g' := by
  obtain ⟨y, hy, hy'⟩ := hmeet
  obtain ⟨hij, hmem⟩ := h.eq_of_meet (i := i) (j := j) (g := g⁻¹ * g')
    ⟨ρ g⁻¹ y, by
      rw [mem_horoball, ← level_apply_linearRep (ρ g), map_inv, IsometryEquiv.apply_inv_self]
      exact hy, by
      rw [mem_horoball, nullAt, map_mul, map_mul, mul_apply_eq_comp, level_apply_linearRep]
      exact hy'⟩
  conv_rhs => rw [← hij, nullAt, show g' = g * (g⁻¹ * g') by group, map_mul, map_mul,
    mul_apply_eq_comp, h.linearRep_null_of_mem (hij ▸ hmem : g⁻¹ * g' ∈ D.stab i)]
  rfl

/-- **Every involution is conjugate to a listed element.** -/
theorem exists_isConj_nearList_of_involution {K : Subgroup G} (h : D.IsCertificate ρ K) {g : G}
    (hg : g * g = 1) : ∃ u ∈ D.nearList, IsConj g u := by
  have hR := log_pos h.one_lt_bigRadius
  have hgg : ∀ v : (ℝ × EuclideanSpace ℝ (Fin 3)), linearRep (ρ g) (linearRep (ρ g) v) = v := fun v
      => by
    rw [← mul_apply_eq_comp, ← map_mul, ← map_mul, hg, map_one, map_one, one_apply_eq_self]
  -- a fixed point, outside all open horoballs or near the orbit
  suffices hy : ∃ (y : HalfSpaceModel 2) (γ : G), ρ g y = y ∧ dist y (ρ γ D.center) < log
      D.bigRadius by
    obtain ⟨y, γ, hfix, hd⟩ := hy
    refine ⟨γ⁻¹ * g * γ, h.mem_ball_list ?_, isConj_iff.2 ⟨γ⁻¹, by group⟩⟩
    rw [← h.cosh_twice_log, cosh_lt_cosh, abs_of_nonneg dist_nonneg,
      abs_of_pos (mul_pos two_pos hR), map_mul, map_mul, IsometryEquiv.mul_apply,
      IsometryEquiv.mul_apply, map_inv, ← (ρ γ).dist_eq, IsometryEquiv.apply_inv_self]
    have h1 := dist_triangle (ρ g (ρ γ D.center)) (ρ g y) (ρ γ D.center)
    rw [IsometryEquiv.dist_eq, hfix, dist_comm (ρ γ D.center) y] at h1
    linarith
  set o := D.center
  set v := hyperboloid o + linearRep (ρ g) (hyperboloid o) with hv
  have hvv : 0 < lorentzProd v v := by
    rw [hv, linearRep_hyperboloid]
    simp only [map_add, LinearMap.add_apply, lorentzProd_hyperboloid, dist_self, cosh_zero]
    linarith [one_le_cosh (dist o (ρ g o)), one_le_cosh (dist (ρ g o) o)]
  have hv1 : 0 < v.1 := by
    rw [hv, linearRep_hyperboloid]
    exact add_pos (time_pos _) (time_pos _)
  obtain ⟨y, c, -, hy⟩ := exists_hyperboloid_eq_smul hvv hv1
  have hfix : ρ g y = y := apply_eq_of_linearRep_smul hy (by
    rw [hv, map_add, hgg]
    exact add_comm _ _)
  obtain ⟨γ, hγ⟩ | ⟨j, γ, hlev⟩ := h.exists_near_or_mem y
  · exact ⟨y, γ, hfix, hγ⟩
  set n := D.nullAt ρ j γ with hn
  have hnull : IsFutureNull n := h.nullAt_isFutureNull j γ
  have hgn : linearRep (ρ g) n = n := by
    have e : linearRep (ρ g) n = D.nullAt ρ j (g * γ) := by
      rw [hn, nullAt, nullAt, map_mul, map_mul, mul_apply_eq_comp]
    rw [e]
    refine h.nullAt_eq_of_meet ⟨y, ?_, hlev⟩
    rw [mem_horoball, ← e]
    have := level_apply_linearRep (ρ g) y n
    rw [hfix] at this
    rw [this]
    exact hlev
  set L := level y n with hL
  have hLpos : 0 < L := hnull.level_pos y
  set s := (L ^ 2 - 1) / (2 * L) with hs
  set w := hyperboloid y + s • n with hw
  have hyy : lorentzProd (hyperboloid y) (hyperboloid y) = 1 := by
    rw [lorentzProd_hyperboloid, dist_self, cosh_zero]
  have hwn : lorentzProd w n = L := by
    simp only [hw, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hnull.1, mul_zero, add_zero]
    rfl
  have hww : lorentzProd w w = L ^ 2 := by
    have hyn : lorentzProd (hyperboloid y) n = L := rfl
    simp only [hw, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hnull.1, hyy, hyn, lorentzProd_comm n (hyperboloid y)]
    rw [hs]
    field_simp
    ring
  obtain ⟨y', c', hc', hy'⟩ := exists_hyperboloid_eq_smul (by rw [hww]; positivity)
    (fst_pos_of_timelike hnull (by rw [hww]; positivity) (by rw [hwn]; exact hLpos))
  have hfix' : ρ g y' = y' := apply_eq_of_linearRep_smul hy' (by
    rw [hw, map_add, map_smul, linearRep_hyperboloid, hfix, hgn])
  have hlev' : level y' n = 1 := by
    have h1 : c' * (c' * L ^ 2) = 1 := by
      have := lorentzProd_hyperboloid y' y'
      rw [dist_self, cosh_zero, hy'] at this
      simpa [hww] using this
    have h2 : level y' n = c' * L := by
      rw [level, hy', map_smul, LinearMap.smul_apply, hwn, smul_eq_mul]
    rw [h2]
    nlinarith [mul_pos hc' hLpos]
  obtain ⟨γ', hγ'⟩ | ⟨j', γ', hmem⟩ := h.exists_near_or_mem y'
  · exact ⟨y', γ', hfix', hγ'⟩
  exfalso
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (isOpen_horoball (D.nullAt ρ j' γ')) y' hmem
  obtain ⟨z, hz, hzn⟩ := exists_mem_ball_horoball hnull (x := y') hr
    (by rw [hlev']; exact one_lt_exp_iff.2 hr)
  have heq := h.nullAt_eq_of_meet ⟨z, hball hz, hzn⟩
  rw [heq] at hmem
  exact lt_irrefl (1 : ℝ) (hlev'.symm.le.trans_lt hmem)

/-- **The members of two lattice vertices.** -/
theorem isMemberList {n : ℕ} (h' : D'.IsCertificate ρ' X'.parity.ker)
    (hm' : D'.Marks X'.ends X'.mark) {e : Fin n → G ≃* G'}
    (hpar : ∀ i, KeepsParity X X' (e i)) {data : Fin n → EndData}
    {mir : Fin n → List (ℕ × ℕ)} (hnodup : ∀ i, ((data i).map fun a => a.1.1).Nodup)
    (hends : ∀ i k, (∃ a ∈ data i, a.1.1 = k) ↔ k ∈ X.ends)
    (hdata : ∀ i, ∀ a ∈ data i, a.1.2 ∈ X'.ends ∧
      (X.mark a.1.1).ActsBy (e i).toMonoidHom (X'.mark a.1.2) (const a.2))
    (hmir : ∀ i, ∀ j ∈ X.mirrors, ∃ j' ∈ X'.mirrors, (j, j') ∈ mir i ∧
      IsConj (e i (X.mirror j)) (X'.mirror j'))
    (hfun : ∀ i, ∀ j j₁ j₂, (j, j₁) ∈ mir i → (j, j₂) ∈ mir i → j₁ = j₂)
    (hcomplete : ∀ φ : G ≃* G', X.parity.ker.map φ.toMonoidHom = X'.parity.ker →
      ∃ (i : Fin n) (x : G'), ∀ g, φ g = x * e i g * x⁻¹) :
    IsMemberList X X' (latticeMembers data mir) (latticeLies e) := by
  have hget : ∀ i k, (latticeMembers data mir)[i]? = some k →
      ∃ h : i < n, k = (constFamily (data ⟨i, h⟩), mir ⟨i, h⟩) := fun i k hk => by
    obtain ⟨h, rfl⟩ := List.getElem?_eq_some_iff.1 hk
    exact ⟨by simpa [latticeMembers] using h, by simp [latticeMembers]⟩
  have hD : Describes _ X.ends ((List.finRange n).map data |>.map constFamily) :=
    h'.describes_constFamilies (m := X.mark) hm' (List.mem_finRange (n := n))
      (fun i => keepsParity_iff.1 (hpar i)) hnodup hends hdata hcomplete
  have hmem : ∀ k ∈ latticeMembers data mir, k.1 ∈ ((List.finRange n).map data).map constFamily :=
    fun k hk => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hk
    exact List.mem_map_of_mem (List.mem_map_of_mem (List.mem_finRange i))
  have hmirror : ∀ (i : Fin n) (ψ : G ≃* G') (x : G'), (∀ g, ψ g = x * e i g * x⁻¹) →
      ∀ j ∈ X.mirrors, ∃ j' ∈ X'.mirrors, (j, j') ∈ mir i ∧
        IsConj (ψ (X.mirror j)) (X'.mirror j') := fun i ψ x hx j hj => by
    obtain ⟨j', hj', hin, hconj⟩ := hmir i j hj
    exact ⟨j', hj', hin, (isConj_iff.2 ⟨x⁻¹, by rw [hx]; group⟩ : IsConj _ (e i (X.mirror j))).trans
      hconj⟩
  refine ⟨fun k hk => hD.bounded _ (hmem k hk), fun k hk => hD.nodup _ (hmem k hk),
    fun k hk => hD.mem_ends _ (hmem k hk), ?_, ?_, ?_, ?_, ?_⟩
  · intro ψ σ M hψ hact
    obtain ⟨i, ⟨x, hx⟩, hi⟩ := h'.exists_index (m := X.mark) hm'
      (fun k a ha => (hends k _).1 ⟨a, ha, rfl⟩) hdata hcomplete (keepsParity_iff.1 hψ) hact
    exact ⟨i, (constFamily (data i), mir i), by simp [latticeMembers], ⟨i.2, x, hx⟩,
      ⟨[], agrees_constFamily_iff.2 hi⟩, hact, hmirror i ψ x hx⟩
  · intro i k hk x σ M hx
    obtain ⟨hi, rfl⟩ := hget i k hk
    refine ⟨e ⟨i, hi⟩, hpar _, ⟨hi, 1, fun g => by simp⟩, ⟨x, hx⟩, fun d hd => ?_, hmir _⟩
    obtain ⟨a, ha, rfl⟩ := (hends _ d).2 hd
    obtain ⟨hσ, hM⟩ := agrees_constFamily_iff.1 hx a ha
    rw [hσ, hM]
    exact hdata _ a ha
  · intro k hk x x' σ σ' M M' h1 h2 d hd
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hk
    obtain ⟨a, ha, rfl⟩ := (hends i d).2 hd
    obtain ⟨hσ, hM⟩ := agrees_constFamily_iff.1 h1 a ha
    obtain ⟨hσ', hM'⟩ := agrees_constFamily_iff.1 h2 a ha
    exact ⟨hσ.trans hσ'.symm, congrArg Matrix.det (hM.trans hM'.symm), fun _ => hM.trans hM'.symm⟩
  · intro k hk j j₁ j₂ h1 h2
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hk
    exact hfun i j j₁ j₂ h1 h2
  · intro i k _
    refine Or.inl fun ψ ψ' _ _ _ _ ⟨hi, x, hx⟩ ⟨_, y, hy⟩ _ _ _ _ => ⟨y * x⁻¹, fun g => ?_⟩
    rw [hx, hy]
    group

/-- **A lattice vertex has no isomorphism keeping parity with a fibred vertex.** -/
theorem not_keepsParity_fibred [Finite J] (h : D.IsCertificate ρ X.parity.ker)
    [X.parity.ker.FiniteIndex] (htf : ∀ g ∈ X.parity.ker, IsOfFinOrder g → g = 1) {t : G'}
    (ht : t ≠ 1) (htp : X'.parity t = 1)
    (hinv : ∀ g, g * t * g⁻¹ = t ∨ g * t * g⁻¹ = t⁻¹) (ψ : G ≃* G') :
    ¬ KeepsParity X X' ψ := fun hψ => by
  have hK : ψ.symm t ∈ X.parity.ker := by
    rw [MonoidHom.mem_ker, ← hψ, ψ.apply_symm_apply, htp]
  suffices hz : ∀ g ∈ X.parity.ker, ∀ z ∈ Subgroup.zpowers (ψ.symm t),
      g * z * g⁻¹ ∈ Subgroup.zpowers (ψ.symm t) from
    ht (by simpa using congrArg ψ (h.eq_one_of_zpowers_invariant htf hK hz))
  intro g _ z hz
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hz
  have hg : g * ψ.symm t * g⁻¹ = ψ.symm t ∨ g * ψ.symm t * g⁻¹ = (ψ.symm t)⁻¹ :=
    (hinv (ψ g)).imp (fun e => ψ.injective (by simpa using e))
      fun e => ψ.injective (by simpa using e)
  rw [← conj_zpow]
  rcases hg with e | e <;> rw [e]
  · exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) k
  · exact Subgroup.zpow_mem _ (Subgroup.inv_mem _ (Subgroup.mem_zpowers _)) k

end IsCertificate

end LatticeData

end LowDimensionalTopology
