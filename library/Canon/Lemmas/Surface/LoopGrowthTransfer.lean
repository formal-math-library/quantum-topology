/-
The growth of loops passes along maps onto the fundamental group.
-/
import Canon.Lemmas.FundamentalGroup.FreeLoopValue
import Canon.Lemmas.Surface.LoopGrowth

/-!
# Transfer of loop growth

If every loop of `Y` is, up to free homotopy, the image of a loop of a part `W` of `X`, and
homeomorphisms of `X` and `Y` agree up to homotopy with one of `W`, then loops of `Y` grow no
faster than loops of `X`: a homomorphism of finitely generated groups multiplies word lengths by
at most a constant.  In particular the growth depends on the homotopy class alone, and it can only
fall when punctures are filled in.

## Main results

* `Group.exists_conjLength_map_le`: homomorphisms are Lipschitz on lengths of conjugacy classes.
* `MonoidHom.IterateGrowthLE.transfer`: the algebra.
* `Homeomorph.LoopGrowthLE.of_semiconj`: the transfer for spaces.
* `Homeomorph.LoopGrowthLE.of_homotopic`: invariance under homotopy.
-/

open scoped unitInterval
open FundamentalGroup (fundamentalGroupMulEquivOfPath map)

noncomputable section

namespace Group

variable {G K : Type*} [Group G] [Group K]

/-- A homomorphism multiplies the lengths of conjugacy classes by at most a constant. -/
theorem exists_conjLength_map_le (f : G →* K) {T : Finset G}
    (hT : Subgroup.closure (T : Set G) = ⊤) {T' : Set K} (hT' : Subgroup.closure T' = ⊤) :
    ∃ m : ℕ, ∀ a, conjLength T' (f a) ≤ m * conjLength (T : Set G) a := by
  have hword : ∀ b : K, ∃ l : List K, (∀ s ∈ l, s ∈ T' ∨ s⁻¹ ∈ T') ∧ l.prod = b := fun b => by
    have hb : b ∈ Subgroup.closure T' := hT' ▸ Subgroup.mem_top b
    rw [← Subgroup.mem_toSubmonoid, Subgroup.closure_toSubmonoid] at hb
    obtain ⟨l, hl, hp⟩ := Submonoid.exists_list_of_mem_closure hb
    exact ⟨l, fun s hs => (hl s hs).imp id id, hp⟩
  choose w hw hwp using hword
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ∀ s, (s ∈ T ∨ s⁻¹ ∈ T) → (w (f s)).length ≤ m := by
    classical
    obtain ⟨m, hm⟩ := ((T ∪ T.image fun s => s⁻¹).image fun s => (w (f s)).length).bddAbove
    refine ⟨m, fun s hs => hm (Finset.mem_coe.2 (Finset.mem_image_of_mem _ ?_))⟩
    rcases hs with hs | hs
    · exact Finset.mem_union_left _ hs
    · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨_, hs, inv_inv s⟩)
  refine ⟨m, fun a => ?_⟩
  obtain ⟨l, hlen, hl, hc⟩ := exists_conjLength_eq hT a
  refine (conjLength_le (T := T') (l := l.flatMap fun s => w (f s)) ?_ ?_).trans ?_
  · intro s hs
    obtain ⟨t, -, ht⟩ := List.mem_flatMap.1 hs
    exact hw _ s ht
  · have : (l.flatMap fun s => w (f s)).prod = f l.prod := by
      clear hlen hl hc
      induction l with
      | nil => simp
      | cons b l ih => simp [hwp, ih]
    rw [this]
    exact f.map_isConj hc
  · rw [← hlen, List.length_flatMap]
    refine (List.sum_le_card_nsmul _ m ?_).trans (by simp [mul_comm])
    intro k hk
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hk
    exact hm s (hl s hs)

end Group

namespace MonoidHom

variable {G H K : Type*} [Group G] [Group H] [Group K]

/-- Endomorphisms that agree up to conjugacy have iterates which agree up to conjugacy. -/
theorem isConj_iterate {θ : G →* G} {ω : H →* H} (h : H →* G)
    (hθ : ∀ a, IsConj (θ (h a)) (h (ω a))) (n : ℕ) (a : H) :
    IsConj (θ^[n] (h a)) (h (ω^[n] a)) := by
  induction n with
  | zero => exact IsConj.refl _
  | succ n ih =>
    rw [Function.iterate_succ_apply' θ, Function.iterate_succ_apply' ω]
    exact (θ.map_isConj ih).trans (hθ _)

/-- Growth passes along a homomorphism `h` and a homomorphism `k` which together are onto. -/
theorem IterateGrowthLE.transfer [Group.FG G] {θ : G →* G} {ω : H →* H} {ψ : K →* K} {r : ℝ}
    (hr : θ.IterateGrowthLE r) (h : H →* G) (k : G →* K)
    (hθ : ∀ a, IsConj (θ (h a)) (h (ω a))) (hψ : ∀ a, IsConj (ψ (k (h a))) (k (h (ω a))))
    (hsurj : Function.Surjective (k.comp h)) : ψ.IterateGrowthLE r := by
  intro T' hT' b
  obtain ⟨a, rfl⟩ := hsurj b
  obtain ⟨T, hT⟩ := Group.FG.out (G := G)
  obtain ⟨m, hm⟩ := Group.exists_conjLength_map_le k hT hT'
  obtain ⟨C, hC⟩ := hr T hT (h a)
  refine ⟨m * C, fun n => ?_⟩
  have h1 : IsConj (ψ^[n] ((k.comp h) a)) (k (θ^[n] (h a))) :=
    (isConj_iterate (k.comp h) hψ n a).trans (k.map_isConj (isConj_iterate h hθ n a)).symm
  rw [Group.conjLength_eq_of_isConj h1, mul_assoc]
  exact le_trans (by exact_mod_cast hm _) (mul_le_mul_of_nonneg_left (hC n) (Nat.cast_nonneg m))

end MonoidHom

namespace FundamentalGroup

variable {X : Type*} [TopologicalSpace X]

/-- Transports along two paths with the same ends differ by a conjugation. -/
theorem isConj_fundamentalGroupMulEquivOfPath_apply {x y : X} (p q : Path x y)
    (a : FundamentalGroup X x) :
    IsConj (fundamentalGroupMulEquivOfPath p a) (fundamentalGroupMulEquivOfPath q a) := by
  have h := fundamentalGroupMulEquivOfPath_loop (p.symm.trans q)
    (fundamentalGroupMulEquivOfPath p a)
  rw [fundamentalGroupMulEquivOfPath_trans, fundamentalGroupMulEquivOfPath_symm_apply] at h
  exact isConj_iff.2 ⟨_, h.symm⟩

/-- A map under which two maps agree up to homotopy commutes with their transported actions up
to conjugation. -/
theorem isConj_transport_map_of_homotopic {W : Type*} [TopologicalSpace W] {F : C(W, X)}
    {φ : C(X, X)} {ω : C(W, W)} (hF : (φ.comp F).Homotopic (F.comp ω)) {w : W}
    (p : Path (ω w) w) {x : X} (q : Path (φ x) x) (s : Path (F w) x) (a : FundamentalGroup W w) :
    IsConj
      (fundamentalGroupMulEquivOfPath q
        (map φ x (fundamentalGroupMulEquivOfPath s (map F w a))))
      (fundamentalGroupMulEquivOfPath s
        (map F w (fundamentalGroupMulEquivOfPath p (map ω w a)))) := by
  obtain ⟨H⟩ := hF
  have h := map_eq_mulEquivOfPath_evalAt H w a
  rw [map_comp_apply, map_comp_apply] at h
  rw [map_fundamentalGroupMulEquivOfPath, map_fundamentalGroupMulEquivOfPath]
  erw [h]
  simp only [← fundamentalGroupMulEquivOfPath_trans]
  exact isConj_fundamentalGroupMulEquivOfPath_apply _ _ _

end FundamentalGroup

namespace Homeomorph

variable {W X Y : Type*} [TopologicalSpace W] [TopologicalSpace X] [TopologicalSpace Y]

/-- **Transfer of loop growth.** If homeomorphisms `φ` of `X` and `ψ` of `Y` agree up to homotopy
with `ω` on a piece `W` whose loops reach every loop of `Y`, the loops of `Y` grow no faster than
those of `X`. -/
theorem LoopGrowthLE.of_semiconj [PathConnectedSpace W] [PathConnectedSpace X]
    [PathConnectedSpace Y] {i : C(W, X)} {k : C(X, Y)} {w : W}
    [Group.FG (FundamentalGroup X (i w))] {φ : X ≃ₜ X} {ψ : Y ≃ₜ Y} {ω : W ≃ₜ W} {r : ℝ}
    (hr : φ.LoopGrowthLE r) (hi : ((φ : C(X, X)).comp i).Homotopic (i.comp (ω : C(W, W))))
    (hk : ((ψ : C(Y, Y)).comp (k.comp i)).Homotopic ((k.comp i).comp (ω : C(W, W))))
    (hsurj : Function.Surjective (map (k.comp i) w)) : ψ.LoopGrowthLE r := by
  intro y q
  let p := PathConnectedSpace.somePath (ω w) w
  let t := PathConnectedSpace.somePath ((k.comp i) w) y
  refine MonoidHom.IterateGrowthLE.transfer
    (θ := (fundamentalGroupMulEquivOfPath
      (PathConnectedSpace.somePath (φ (i w)) (i w))).toMonoidHom.comp (map (φ : C(X, X)) (i w)))
    (ω := (fundamentalGroupMulEquivOfPath p).toMonoidHom.comp (map (ω : C(W, W)) w))
    (hr _ _) (map i w) ((fundamentalGroupMulEquivOfPath t).toMonoidHom.comp (map k (i w)))
    (fun a => ?_) (fun a => ?_) fun b => ?_
  · have h := FundamentalGroup.isConj_transport_map_of_homotopic hi p
      (PathConnectedSpace.somePath (φ (i w)) (i w)) (Path.refl (i w)) a
    rwa [FundamentalGroup.fundamentalGroupMulEquivOfPath_refl,
      FundamentalGroup.fundamentalGroupMulEquivOfPath_refl] at h
  · have h := FundamentalGroup.isConj_transport_map_of_homotopic hk p q t a
    rw [FundamentalGroup.map_comp_apply, FundamentalGroup.map_comp_apply] at h
    exact h
  · obtain ⟨a, ha⟩ := hsurj ((fundamentalGroupMulEquivOfPath t).symm b)
    refine ⟨a, ?_⟩
    show fundamentalGroupMulEquivOfPath t (map k (i w) (map i w a)) = b
    rw [← FundamentalGroup.map_comp_apply, ha]
    exact MulEquiv.apply_symm_apply _ b

/-- Homotopic homeomorphisms have loops of the same growth. -/
theorem LoopGrowthLE.of_homotopic [PathConnectedSpace X] {x : X}
    [Group.FG (FundamentalGroup X x)] {φ ψ : X ≃ₜ X} {r : ℝ} (hr : φ.LoopGrowthLE r)
    (h : ContinuousMap.Homotopic (ψ : C(X, X)) (φ : C(X, X))) : ψ.LoopGrowthLE r := by
  have : Group.FG (FundamentalGroup X ((ContinuousMap.id X) x)) :=
    inferInstanceAs (Group.FG (FundamentalGroup X x))
  refine hr.of_semiconj (i := ContinuousMap.id X) (k := ContinuousMap.id X) (w := x) (ω := φ)
    (ContinuousMap.Homotopic.refl _) h ?_
  intro b
  exact ⟨b, FundamentalGroup.map_id_apply x b⟩

end Homeomorph
