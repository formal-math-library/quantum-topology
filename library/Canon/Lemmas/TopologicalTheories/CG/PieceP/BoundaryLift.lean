/-
The zero surgery along the lift inside the cover of a degree.
-/
import Canon.Lemmas.CassonGordon.Acyclicity.Evaluation
import Canon.Lemmas.TopologicalTheories.CG.PieceP.DegreeCover
import Canon.Lemmas.Topology.CirclePower.Basic
import Canon.Lemmas.Topology.CirclePower.Core

/-!
# The pull-back by a power inside the cover of a degree

Let `a` be an integral cocycle on `X` that is, on the loops of an embedded `Y`, the winding of a
map `U` to the circle, and let `π : N → Y` and `φ : N → S¹` identify `N` with the pull-back of `U`
by the `n`-th power map.  Then `N` is the part over `Y` of the cover of `a` with `n` sheets, and
`n` times the degree of a loop of `N` is the winding downstairs.

## Main results

* `FarTopology.CG.DegreeCover.exists_boundaryLift`: the embedding and its degree.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology SingularSimplex Set Function Topology
open SingularHomology CassonGordon Knot.CassonGordon
open Knot.IsZeroSurgeryOfLift (chainClass)
open SingularHomology (integralH1)

noncomputable section

namespace FarTopology.CG

variable {X Y N : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace N]

/-- The value of an integral winding on the class of a loop of the circle map. -/
theorem apply_loop_comp_eq {a : singularCochain X ℤ 1} {iY : C(Y, X)} {U : C(Y, Circle)}
    (hloop : ∀ (y : Y) (γ : Path y y), a (ofPath (γ.map iY.continuous)) =
      Hurewicz.circleHomologyOneEquiv (coeffEquiv.{0} ℤ)
        (integralH1.map U (chainClass (Finsupp.single (ofPath γ) 1))))
    (π : C(N, Y)) {x : N} (γ : Path x x) :
    a (singularSimplexMap 1 (iY.comp π) (ofPath γ)) =
      Hurewicz.circleHomologyOneEquiv (coeffEquiv.{0} ℤ)
        (integralH1.map U (integralH1.map π (chainClass (Finsupp.single (ofPath γ) 1)))) := by
  have e : singularSimplexMap 1 (iY.comp π) (ofPath γ) =
      ofPath ((γ.map π.continuous).map iY.continuous) := ext_toMap fun s => by
    rw [toMap_singularSimplexMap, ContinuousMap.comp_apply, toMap_ofPath, toMap_ofPath]
    rfl
  rw [e, hloop, chainClass_ofPath, chainClass_ofPath, loopClass_path_map π γ]

namespace DegreeCover

variable {a : singularCochain X ℤ 1} {n : ℕ} [NeZero n]

/-- **The boundary upstairs.** -/
theorem exists_boundaryLift [T2Space X] [CompactSpace N] [PathConnectedSpace N]
    [LocallyPathConnectedSpace N] [PathConnectedSpace Y] (C : DegreeCover a n)
    (ha : a ∈ singularCocyclesB ℤ X ℤ 1) {iY : C(Y, X)} (hiY : Injective iY) {U : C(Y, Circle)}
    (hloop : ∀ (y : Y) (γ : Path y y), a (ofPath (γ.map iY.continuous)) =
      Hurewicz.circleHomologyOneEquiv (coeffEquiv.{0} ℤ)
        (integralH1.map U (chainClass (Finsupp.single (ofPath γ) 1))))
    {z : integralH1 Y}
    (hz : Hurewicz.circleHomologyOneEquiv (coeffEquiv.{0} ℤ) (integralH1.map U z) = 1)
    {π : C(N, Y)} (hπ : IsCoveringMap π) {φ : C(N, Circle)} (hroot : ∀ b, φ b ^ n = U (π b))
    (hinj : Injective fun b => (π b, φ b)) (hsurj : ∀ y v, v ^ n = U y → ∃ b, π b = y ∧ φ b = v)
    {d : integralH1 N →+ ℤ} {ε : ℤ}
    (hd : ∀ x, Hurewicz.circleHomologyOneEquiv (coeffEquiv.{0} ℤ)
      (integralH1.map U (integralH1.map π x)) = n * (ε * d x)) :
    ∃ ι : C(N, C.E), IsEmbedding ι ∧ range ι = C.proj ⁻¹' range iY ∧
      (∀ b, C.proj (ι b) = iY (π b)) ∧
      ∀ (x : N) (γ : Path x x),
        C.degree (ofPath (γ.map ι.continuous)) =
          ε * d (chainClass (Finsupp.single (ofPath γ) 1)) := by
  classical
  have hval : ∀ {x : N} (γ : Path x x), a (singularSimplexMap 1 (iY.comp π) (ofPath γ)) =
      n * (ε * d (chainClass (Finsupp.single (ofPath γ) 1))) := fun γ => by
    rw [apply_loop_comp_eq hloop π γ, hd]
  -- the primitive modulo `n`
  have han : (fun e => ((a (singularSimplexMap 1 (iY.comp π) e) : ℤ) : ZMod n)) ∈
      singularCocyclesB ℤ N (ZMod n) 1 :=
    hom_mem_singularCocycles (Int.castAddHom (ZMod n))
      (singularCocycleMap ℤ ℤ 1 (iY.comp π) ⟨a, ha⟩).2
  obtain ⟨b₀⟩ := (inferInstance : Nonempty N)
  obtain ⟨c, hc⟩ := exists_primitive_of_forall_loop han b₀ fun γ => by
    show ((a _ : ℤ) : ZMod n) = 0
    rw [hval]
    simp
  obtain ⟨ι, hιp, hιv⟩ := C.isCocycleCover.exists_lift C.isCoveringMap.isLocalHomeomorph
    (iY.comp π) c hc
  have hp : ∀ b, C.proj (ι b) = iY (π b) := hιp
  -- the fibres
  have hfib : ∀ (b : N) (k : ZMod n), ∃ b', π b' = π b ∧ c b' = c b + k := fun b k => by
    obtain ⟨j, rfl⟩ := ZMod.intCast_surjective k
    obtain ⟨q, hq⟩ := Hurewicz.loopClass_surjective (ψ := coeffEquiv.{0} ℤ) (π b) (j • z)
    induction q using Additive.rec with | ofMul q =>
    induction q using Quotient.inductionOn with | h δ =>
    obtain ⟨Γ₀, h₁, h₀⟩ : ∃ Γ : C(unitInterval, N), π ∘ Γ = δ ∧ Γ 0 = b :=
      hπ.exists_path_lifts δ.toContinuousMap b δ.source
    let Γ : Path b (Γ₀ 1) := { toContinuousMap := Γ₀, source' := h₀, target' := rfl }
    refine ⟨Γ₀ 1, (congrFun h₁ 1).trans δ.target, ?_⟩
    have h := hc (ofPath Γ)
    rw [toMap_ofPath_vertex_zero, toMap_ofPath_vertex_one] at h
    rw [← h]
    congr 1
    have e : singularSimplexMap 1 (iY.comp π) (ofPath Γ) = ofPath (δ.map iY.continuous) :=
      ext_toMap fun s => by
        rw [toMap_singularSimplexMap, ContinuousMap.comp_apply, toMap_ofPath, toMap_ofPath]
        exact congrArg iY (congrFun h₁ _)
    show ((a _ : ℤ) : ZMod n) = _
    rw [e, hloop, chainClass_ofPath]
    erw [hq]
    rw [map_zsmul, map_zsmul, hz, zsmul_eq_mul, Int.cast_id, mul_one]
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hιinj : Injective ι := fun b b' h => by
    have hπb : π b = π b' := hiY ((hp b).symm.trans ((congrArg C.proj h).trans (hp b')))
    have hroots : ∀ w : ↥(π ⁻¹' {π b}), φ w ∈ (fun v : Circle => v ^ (n : ℤ)) ⁻¹' {U (π b)} :=
      fun w => by
        show φ w ^ (n : ℤ) = _
        rw [zpow_natCast, hroot, show π w = π b from w.2]
    have : Finite ↥((fun v : Circle => v ^ (n : ℤ)) ⁻¹' {U (π b)}) :=
      Circle.finite_zpow_preimage hn _
    have hφi : Injective fun w : ↥(π ⁻¹' {π b}) => (⟨φ w, hroots w⟩ :
        ↥((fun v : Circle => v ^ (n : ℤ)) ⁻¹' {U (π b)})) := fun w w' hw =>
      Subtype.ext (hinj (Prod.ext (w.2.trans w'.2.symm) (congrArg Subtype.val hw)))
    have : Finite ↥(π ⁻¹' {π b}) := Finite.of_injective _ hφi
    have hle : Nat.card ↥(π ⁻¹' {π b}) ≤ Nat.card (ZMod n) := by
      rw [Nat.card_zmod, ← Circle.card_zpow_preimage hn (U (π b))]
      exact Nat.card_le_card_of_injective _ hφi
    have hs : Surjective fun w : ↥(π ⁻¹' {π b}) => c w := fun k => by
      obtain ⟨b'', hb'', hk⟩ := hfib b (k - c b)
      exact ⟨⟨b'', hb''⟩, hk.trans (add_sub_cancel (c b) k)⟩
    exact congrArg Subtype.val ((hs.bijective_of_nat_card_le hle).1 (a₁ := ⟨b, rfl⟩)
      (a₂ := ⟨b', hπb.symm⟩) (by
        show c b = c b'
        rw [← hιv, ← hιv, h]))
  have : T2Space C.E := C.isCoveringMap.t2Space
  refine ⟨ι, (ι.continuous.isClosedEmbedding hιinj).isEmbedding,
    subset_antisymm (range_subset_iff.2 fun b => ⟨_, (hp b).symm⟩) ?_, hp, fun x γ => ?_⟩
  · rintro y ⟨m, hm⟩
    obtain ⟨t, ht⟩ := Circle.exp_surjective (U m)
    obtain ⟨b, rfl, -⟩ := hsurj m (Circle.exp (t / n)) (by
      rw [← Circle.exp_nsmul, nsmul_eq_mul, mul_div_cancel₀ t (Nat.cast_ne_zero.2 hn.ne')]
      exact ht)
    obtain ⟨b', hb', hk⟩ := hfib b ((C.value y : ZMod n) - c b)
    refine ⟨b', C.isCocycleCover.eq_of_eq ?_ ?_⟩
    · rw [hp, hb', hm]
    · show (C.value (ι b') : ZMod n) = _
      rw [hιv, hk]
      abel
  · have h := C.apply_map_path (γ.map ι.continuous)
    rw [sub_self, add_zero] at h
    refine (mul_left_cancel₀ (Int.natCast_ne_zero.2 hn.ne') ?_).symm
    rw [← h, ← hval γ]
    refine congrArg a (ext_toMap fun s => ?_)
    rw [toMap_singularSimplexMap, ContinuousMap.comp_apply, toMap_ofPath, toMap_ofPath]
    exact (hp _).symm

end DegreeCover

end FarTopology.CG
