import Canon.Bridge.Proofs.MarkedSkein.Irreducible
import Canon.Bridge.Proofs.MullerSkein.Monogon
import Canon.Lemmas.Links3.Proofs.Skein.LocalizedSkein
import Canon.Other.Proofs.QuantumGroup.Cluster.MarkedSurface
import Canon.Published3.Skein.ArcAlgebra

/-!
# The two arc algebras

On a triangulated surface with its marked points on the boundary the isomorphism of the localised
skein algebras maps the subalgebra of arcs and inverses of boundary arcs to the official one: the
classes of the links that are simple arcs are, up to powers of `v`, the classes of the bands over
simple arcs that cut out no disc, and the others are zero.

## Main results

* `Published3.Links.ArcAlgebra.exists_map_arcAlgebra_eq`
-/

noncomputable section

open Set Metric
open scoped Manifold

namespace Published3.Links.ArcAlgebra

open Canon.MarkedSurface Skein.MullerSkein Skein.MullerSkein.IsQuantumBracelet
open Manifold.Orientation (ofOther)

variable {M : Canon.MarkedSurface} {R : Type*} [CommRing R] {v : Rˣ} {γ : ℝ → M.carrier}
  {η : ℝ → ℝ} {r : ℝ} {T : Skein.MarkedTangle (𝓡∂ 2) (M.marked : Set M.carrier)}

/-- A band over an arc that is the curve of a link has the class of this link, up to a power
of `v`. -/
theorem exists_mk_eq_smul_liftValue (hM : M.BoundaryMarked) {L : Link M} (hn : L.numCurves = 1)
    (hL : ∀ j, L.isArc j = true ∧ L.curve j = γ)
    (hcross : ∀ j k, ∀ s ∈ innerDomain (L.isArc j), ∀ t ∈ innerDomain (L.isArc k),
      L.curve j s = L.curve k t → j = k ∧ ∃ m : ℤ, t = s + m)
    (hT : IsBandOver T γ η r) :
    ∃ n : ℤ, mk (ofOther M.orientation) (M.marked : Set M.carrier) R (v ^ 2) T =
      ((v ^ n : Rˣ) : R) • liftValue hM (ofOther M.orientation) v L := by
  have hsub : Subsingleton (Fin L.numCurves) := Fin.subsingleton_iff_le_one.2 hn.le
  let j : Fin L.numCurves := ⟨0, hn.symm ▸ one_pos⟩
  have h0 : γ 0 ∈ M.marked := (hL j).2 ▸ L.isTransverse.end_mem_marked (hL j).1 false
  obtain ⟨a, ha, -, hη⟩ := exists_isSimpleCurve_of_isBandOver hT
  obtain rfl : a = true := by
    cases a
    · exact absurd h0 (ha.notMem_marked hM (mem_univ _))
    · rfl
  obtain ⟨hηc, hηe⟩ := hη rfl
  have hend : ∀ x y : Bool, x ≠ y → γ (endParam x) = γ (endParam y) →
      2 * r < |η (endParam x) - η (endParam y)| := by
    intro x y hxy e
    cases x <;> cases y
    · exact absurd rfl hxy
    · exact hηe (congrArg _ e)
    · rw [abs_sub_comm]
      exact hηe (congrArg _ e.symm)
    · exact absurd rfl hxy
  have hr := hT.1
  have H : IsLiftHeight L (fun _ => η) r :=
    { contDiffOn := fun i => by
        rw [(hL i).1]
        exact hηc
      periodic := fun i h => by simp [(hL i).1] at h
      crossing := fun a b s hs t ht e hne => absurd (hcross a b s hs t ht e) hne
      width_pos := hr
      crossing_gap := fun a b s hs t ht e hne => absurd (hcross a b s hs t ht e) hne
      end_ne := fun a _ x b _ y e hne h => by
        have := hend x y (fun h' => hne ⟨Subsingleton.elim _ _, h'⟩) (by
          rwa [(hL a).2, (hL b).2] at e)
        rw [h] at this
        simp at this
        linarith
      end_gap := fun a _ x b _ y e hne =>
        hend x y (fun h' => hne ⟨Subsingleton.elim _ _, h'⟩) (by rwa [(hL a).2, (hL b).2] at e) }
  have hTe : liftTangle hM H = T := by
    refine Skein.MarkedTangle.ext_points ?_
    rw [hT.2.2.1]
    ext p
    rw [mem_liftTangle_iff]
    constructor
    · rintro ⟨i, t, ht, s, hs, rfl⟩
      rw [(hL i).1] at ht
      exact ⟨(t, s), ⟨ht, hs⟩, by rw [liftBand, (hL i).2]⟩
    · rintro ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩
      exact ⟨j, t, by rw [(hL j).1]; exact ht, s, hs, by rw [liftBand, (hL j).2]⟩
  refine ⟨-liftExponent L fun _ => η, ?_⟩
  rw [(hasLiftExchange hM v).liftValue_eq_smul_mk H, smul_smul, ← Units.val_mul, ← zpow_add,
    neg_add_cancel, zpow_zero, Units.val_one, one_smul, liftClass, hTe]

/-- The class of a simple arc of links is, up to a power of `v`, that of a band over an arc. -/
theorem exists_isBandOver (hM : M.BoundaryMarked) {L : Link M} (hL : L.IsSimpleArc) (v : Rˣ) :
    ∃ (T : Skein.MarkedTangle (𝓡∂ 2) (M.marked : Set M.carrier)) (γ : ℝ → M.carrier)
      (η : ℝ → ℝ) (r : ℝ), IsBandOver T γ η r ∧ γ 0 ∈ (𝓡∂ 2).boundary M.carrier ∧
      ∃ n : ℤ, liftValue hM (ofOther M.orientation) v L = ((v ^ n : Rˣ) : R) •
        mk (ofOther M.orientation) (M.marked : Set M.carrier) R (v ^ 2) T := by
  let X : IntegerLamination M :=
    { toCurveDiagram := L.toCurveDiagram
      isIrreducible := hL.2.1
      weight := fun _ => 1
      weight_pos := fun _ => one_pos
      not_isotopic := fun j k hjk => absurd (Fin.ext (by have := hL.1; omega)) hjk }
  let j : Fin X.numCurves := ⟨0, hL.1.symm ▸ one_pos⟩
  have hj : ∀ i : Fin L.numCurves, i = j := fun i => Fin.ext (by have := hL.1; omega)
  obtain ⟨γ, η, r, T, himg, hT⟩ := X.exists_isBandOver hM j
  obtain ⟨hpar, -⟩ := IntegerLamination.exists_reparam_arc hM (hL.2.2 j).1 hT himg
  refine ⟨T, γ, η, r, hT, ((core_of_arcBand hpar).2.2.2.2 0 (by simp)).2 (.inl rfl), ?_⟩
  have hs : L.SameCrossings (X.componentLink j) := by
    refine ⟨?_, fun x hx => ?_⟩
    · ext x
      simp only [CurveDiagram.mem_image]
      constructor
      · rintro ⟨i, t, ht, hx⟩
        obtain rfl := hj i
        exact ⟨(0 : Fin 1), t, ht, hx⟩
      · rintro ⟨_, t, ht, hx⟩
        exact ⟨j, t, ht, hx⟩
    · have hxm : x ∉ M.marked := hx.elim id fun h h' => h (hM h')
      funext u w
      refine propext ⟨?_, fun h => absurd h (X.not_isOver_componentLink j x u w)⟩
      rintro ⟨i, s, hs, k, t, ht, hi, hk, hlt, -, -⟩
      obtain rfl := hj i
      obtain rfl := hj k
      have hs' := CurveDiagram.mem_innerDomain_of_notMem_marked hs (hi ▸ hxm)
      have ht' := CurveDiagram.mem_innerDomain_of_notMem_marked ht (hk ▸ hxm)
      obtain ⟨-, m, rfl⟩ := hL.2.1.1 _ _ s hs' t ht' (hi.trans hk.symm)
      rw [(hL.2.2 _).1] at hs' ht'
      have h1 : (m : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [hs'.1, ht'.2]
      have h2 : ((-1 : ℤ) : ℝ) < m := by push_cast; linarith [hs'.2, ht'.1]
      rw [Int.cast_lt] at h1 h2
      obtain rfl : m = 0 := by omega
      simp at hlt
  rw [(hasLiftExchange hM v).liftValue_eq_smul_of_sameCrossings hs,
    IntegerLamination.mk_eq_smul_liftValue hM (hasLiftExchange hM v) hT himg]
  refine ⟨L.endpointTwist - (X.componentLink j).endpointTwist +
    selfExponent (ofOther M.orientation) (M.marked : Set M.carrier) γ η, ?_⟩
  rw [smul_smul, ← Units.val_mul, ← zpow_add, add_neg_cancel_right]

/-- The class of a band over an arc is zero or, up to a power of `v`, that of a simple arc of
links. -/
theorem mk_eq_zero_or_exists_isSimpleArc (hM : M.BoundaryMarked) (hT : IsBandOver T γ η r)
    (h0 : γ 0 ∈ (𝓡∂ 2).boundary M.carrier) (R : Type*) [CommRing R] (v : Rˣ) :
    mk (ofOther M.orientation) (M.marked : Set M.carrier) R (v ^ 2) T = 0 ∨
      ∃ L : Link M, L.IsSimpleArc ∧
        ∃ n : ℤ, mk (ofOther M.orientation) (M.marked : Set M.carrier) R (v ^ 2) T =
          ((v ^ n : Rˣ) : R) • liftValue hM (ofOther M.orientation) v L := by
  obtain ⟨a, ha, -, -⟩ := exists_isSimpleCurve_of_isBandOver hT
  obtain rfl : a = true := by
    cases a
    · exact absurd h0 (((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
        (ha.interior 0 (mem_univ _)))
    · rfl
  obtain ⟨-, γ', T', -, -, -, -, hfam, hreg, hT', hiso, -⟩ :=
    exists_regularBands hM (ofOther M.orientation) (a := fun _ : Fin 1 => true) (γ := fun _ => γ)
      ⟨fun _ => ha, fun _ _ _ _ _ _ _ => Subsingleton.elim _ _⟩ (fun _ => hT) M.marked subset_rfl
  obtain ⟨δ, rfl⟩ : ∃ δ, γ' = fun _ => δ := ⟨γ' 0, funext fun k => by rw [Subsingleton.elim k 0]⟩
  have hcross : ∀ j k : Fin 1, ∀ s ∈ innerDomain true, ∀ t ∈ innerDomain true, δ s = δ t →
      j = k ∧ ∃ m : ℤ, t = s + m := fun j k s hs t ht e =>
    ⟨Subsingleton.elim _ _, (hfam.curve 0).simple s hs t ht e⟩
  let L : Link M :=
    { numCurves := 1
      isArc := fun _ => true
      curve := fun _ => δ
      isTransverse := hfam.isTransverseMulticurve hM hreg
      height := fun _ _ => 0
      continuous_height := fun _ => continuous_const
      periodic_height := fun _ h => absurd h (by simp)
      height_ne := fun j k s hs t ht e hne => absurd (hcross j k s hs t ht e) hne }
  have hmk : mk (ofOther M.orientation) (M.marked : Set M.carrier) R (v ^ 2) T =
      mk (ofOther M.orientation) (M.marked : Set M.carrier) R (v ^ 2) (T' 0) :=
    congrArg (fun c => Submodule.Quotient.mk (Finsupp.single c (1 : R)))
      (Quot.eqvGen_sound (hiso 0))
  obtain ⟨n, hn⟩ := exists_mk_eq_smul_liftValue (v := v) hM (L := L) rfl (fun _ => ⟨rfl, rfl⟩)
    hcross (hT' 0)
  rw [hmk, hn]
  by_cases hirr : L.IsIrreducible
  · exact .inr ⟨L, ⟨rfl, hirr, fun _ => ⟨rfl, fun _ => rfl⟩⟩, n, rfl⟩
  · obtain ⟨i, f, hf, hfe, -⟩ : ∃ i : Fin 1, ∃ f : closedBall (0 : ℂ) 1 → M.carrier,
        Topology.IsEmbedding f ∧ f '' {z | ‖(z : ℂ)‖ = 1} = L.toCurveDiagram.component i ∧
        (f '' {z | ‖(z : ℂ)‖ < 1} ∩ M.marked).ncard ≤ 0 := by
      by_contra h
      exact hirr ⟨hcross, fun i hi => h ⟨i, hi⟩⟩
    refine .inl ?_
    rw [(hasLiftExchange hM v).liftValue_eq_zero_of_circle rfl rfl hf hfe.ge
      ((CurveDiagram.IsCrossingless.circle_eq_component (D := L.toCurveDiagram) hcross i hf
        hfe.le).2 rfl) fun s hs t ht e => ?_, smul_zero]
    obtain ⟨m, rfl⟩ := (hcross i i s hs t ht e).2
    have h1 : (m : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [hs.1, ht.2]
    have h2 : ((-1 : ℤ) : ℝ) < m := by push_cast; linarith [hs.2, ht.1]
    rw [Int.cast_lt] at h1 h2
    obtain rfl : m = 0 := by omega
    simp

/-- A multiple by a power of a unit lies in a subalgebra only if the element does. -/
theorem mem_of_zpow_smul_mem {A : Type*} [Ring A] [Algebra R A] {B : Subalgebra R A} {v : Rˣ}
    {n : ℤ} {x : A} (h : ((v ^ n : Rˣ) : R) • x ∈ B) : x ∈ B := by
  have := B.smul_mem h ((v ^ (-n) : Rˣ) : R)
  rwa [smul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one,
    one_smul] at this

/-- **The two arc algebras agree.**  Let `M` be a triangulated surface with its marked points on the
boundary.  The isomorphism of the localised skein algebras that sends every link to the class of its
lifts maps the arc algebra of links onto the official one. -/
theorem exists_map_arcAlgebra_eq (TT : Canon.IdealTriangulation M) (hM : M.BoundaryMarked)
    {R : Type*} [CommRing R] (v : Rˣ) :
    ∃ Ψ : LocalizedSkeinAlgebra M R v ≃ₐ[R]
        localizedSkeinAlgebra (ofOther M.orientation) (M.marked : Set M.carrier) R (v ^ 2),
      (∀ L, Ψ (MullerAlgebra.toLocalized R v (MullerAlgebra.mk R v L)) =
        toLocalizedSkeinAlgebra (ofOther M.orientation) (M.marked : Set M.carrier) R (v ^ 2)
          (liftValue hM (ofOther M.orientation) v L)) ∧
      (Canon.MarkedSurface.arcAlgebra M R v).map (Ψ : _ →ₐ[R] _) =
        Published3.arcAlgebra (ofOther M.orientation) (M.marked : Set M.carrier) R (v ^ 2) := by
  obtain ⟨ψ, Ψ, hψ, hΨ⟩ := LocalizedSkein.exists_algEquiv_localizedSkeinAlgebra TT hM v
  set ι := toLocalizedSkeinAlgebra (ofOther M.orientation) (M.marked : Set M.carrier) R (v ^ 2)
  have hΨL : ∀ L, Ψ (MullerAlgebra.toLocalized R v (MullerAlgebra.mk R v L)) =
      ι (liftValue hM (ofOther M.orientation) v L) := fun L => by rw [hΨ, hψ]
  refine ⟨Ψ, hΨL, le_antisymm ?_ ?_⟩
  · rw [Canon.MarkedSurface.arcAlgebra, AlgHom.map_adjoin]
    refine Algebra.adjoin_le ?_
    rintro _ ⟨x, ⟨L, hL, rfl⟩ | ⟨L, hL, hB, -, h1⟩, rfl⟩
    · obtain ⟨T, γ, η, r, hT, h0, n, e⟩ := exists_isBandOver (R := R) hM hL v
      have hm : ι (mk _ _ R (v ^ 2) T) ∈
          Published3.arcAlgebra (ofOther M.orientation) (M.marked : Set M.carrier) R (v ^ 2) :=
        Algebra.subset_adjoin ⟨T, γ, η, r, hT, h0, .inl rfl⟩
      show Ψ _ ∈ _
      rw [hΨL, e, map_smul]
      exact Subalgebra.smul_mem _ hm _
    · obtain ⟨y, hy, n, e⟩ :=
        LocalizedSkein.exists_mem_boundaryCurveClasses TT hM ψ.toAlgHom hψ hB
      obtain ⟨T, γ, η, r, hT, hγ, rfl⟩ := hy
      obtain ⟨a, ha, -, -⟩ := exists_isSimpleCurve_of_isBandOver hT
      obtain ⟨rfl, -⟩ := BoundaryCurve.exists_isArcHomotopic_edge TT hM ha hγ
      refine mem_of_zpow_smul_mem (v := v) (n := n) (Algebra.subset_adjoin
        ⟨T, γ, η, r, hT, hM (ha.end_mem rfl false), .inr ⟨hγ, ?_⟩⟩)
      have h2 := congrArg Ψ h1
      rw [map_mul, map_one, hΨ, show ψ (MullerAlgebra.mk R v L) = _ from e, map_smul,
        mul_smul_comm] at h2
      rw [smul_mul_assoc]
      exact h2
  · refine Algebra.adjoin_le ?_
    rintro x ⟨T, γ, η, r, hT, h0, rfl | ⟨hγ, hx⟩⟩
    · rcases mk_eq_zero_or_exists_isSimpleArc hM hT h0 R v with e | ⟨L, hL, n, e⟩
      · rw [e, map_zero]
        exact Subalgebra.zero_mem _
      · rw [e, map_smul]
        exact Subalgebra.smul_mem _
          (Subalgebra.mem_map.2 ⟨_, Algebra.subset_adjoin (.inl ⟨L, hL, rfl⟩), hΨL L⟩) _
    · obtain ⟨L, hB, n, e⟩ :=
        LocalizedSkein.exists_isBoundaryCurve TT hM ψ.toAlgHom hψ ⟨T, γ, η, r, hT, hγ, rfl⟩
      obtain ⟨i, L', m, hi, hL', e'⟩ := TT.exists_isEdgeLink_of_isBoundaryCurve hM hB R v
      obtain ⟨L₀, hL₀, hB₀⟩ :=
        TT.exists_isEdgeLink_isBoundaryCurve hM ((TT.gluing_isBoundaryEdge_iff i).1 hi)
      obtain ⟨u, hu⟩ := isUnit_toLocalized_boundaryCurve (R := R) (v := v) L₀ hB₀
      refine mem_of_zpow_smul_mem (v := v) (n := n + m) (Subalgebra.mem_map.2
        ⟨(u⁻¹ : (LocalizedSkeinAlgebra M R v)ˣ), Algebra.subset_adjoin
          (.inr ⟨L₀, hL₀.1, hB₀, by rw [← hu, Units.mul_inv], by rw [← hu, Units.inv_mul]⟩), ?_⟩)
      have h2 : ((v ^ (n + m) : Rˣ) : R) • x * Ψ u = 1 := by
        rw [← hx, e, e', hL'.mk_eq_mk hL₀ hM v, hu, hΨ, map_smul, map_smul, map_smul, smul_smul,
          ← Units.val_mul, ← zpow_add, mul_smul_comm, smul_mul_assoc]
        rfl
      show Ψ _ = _
      rw [← one_mul (Ψ _), ← h2, mul_assoc, ← map_mul, Units.mul_inv, map_one, mul_one]

end Published3.Links.ArcAlgebra
