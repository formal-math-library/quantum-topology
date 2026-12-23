/-
Linearity of turnings in the class.
-/
import Canon.Lemmas.ThreeDIndex.Homology.Splice
import Mathlib.Data.Int.Lemmas
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Tactic.Module

/-!
# Turnings of essential curves are linear in the class

Modulo balanced weights the turning of essential curves is a function of the class.  It is
homogeneous and adds over components of the surface.  On each component with a basis of two
classes the pairing is twice the determinant up to sign, so splicing gives additivity on pairs of
classes with unit determinant, and Euclid's algorithm gives linearity.
-/

noncomputable section

open Finset

namespace TuraevViro.DartSurface

open LevelSelect GluedTetrahedra

/-- A homogeneous function on `ℤ × ℤ` that adds on bases is linear. -/
theorem eq_smul_add_smul_of_unimodular {Q : Type*} [AddCommGroup Q] (f : ℤ × ℤ → Q)
    (hsmul : ∀ (k : ℤ) v, f (k • v) = k • f v)
    (hadd : ∀ u v : ℤ × ℤ, (u.1 * v.2 - u.2 * v.1).natAbs = 1 → f (u + v) = f u + f v)
    (v : ℤ × ℤ) : f v = v.1 • f (1, 0) + v.2 • f (0, 1) := by
  set g : ℤ × ℤ → Q := fun v => f v - (v.1 • f (1, 0) + v.2 • f (0, 1))
  have gsmul : ∀ (k : ℤ) v, g (k • v) = k • g v := fun k v => by
    simp only [g, hsmul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_smul, smul_sub, smul_add]
  have gadd : ∀ u v : ℤ × ℤ, (u.1 * v.2 - u.2 * v.1).natAbs = 1 → g (u + v) = g u + g v :=
    fun u v h => by
      simp only [g, hadd u v h, Prod.fst_add, Prod.snd_add, add_smul]
      abel
  have key : ∀ (n : ℕ) (u v : ℤ × ℤ), (u.1 * v.2 - u.2 * v.1).natAbs = 1 → g u = 0 → g v = 0 →
      ∀ p q : ℤ, p.natAbs + q.natAbs ≤ n → g (p • u + q • v) = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro u v huv hu hv p q hn
      rcases eq_or_ne p 0 with rfl | hp
      · rw [zero_smul, zero_add, gsmul, hv, smul_zero]
      rcases eq_or_ne q 0 with rfl | hq
      · rw [zero_smul, add_zero, gsmul, hu, smul_zero]
      -- the sign that makes the coefficients smaller
      obtain ⟨σ, hσ, hσ'⟩ : ∃ σ : ℤ, σ.natAbs = 1 ∧
          ((q.natAbs ≤ p.natAbs ∧ (p - σ * q).natAbs < p.natAbs) ∨
            (p.natAbs < q.natAbs ∧ (q - σ * p).natAbs < q.natAbs)) := by
        rcases Int.lt_or_lt_of_ne hp with h1 | h1 <;> rcases Int.lt_or_lt_of_ne hq with h2 | h2
        · exact ⟨1, rfl, by omega⟩
        · exact ⟨-1, rfl, by omega⟩
        · exact ⟨-1, rfl, by omega⟩
        · exact ⟨1, rfl, by omega⟩
      rcases hσ' with ⟨-, hlt⟩ | ⟨-, hlt⟩
      · have hdet : (u.1 * (σ • u + v).2 - u.2 * (σ • u + v).1).natAbs = 1 := by
          convert huv using 2
          simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          ring
        have hv' : g (σ • u + v) = 0 := by
          rw [gadd _ _ ?_, gsmul, hu, hv, smul_zero, add_zero]
          rw [show (σ • u).1 * v.2 - (σ • u).2 * v.1 = σ * (u.1 * v.2 - u.2 * v.1) by
            simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring, Int.natAbs_mul, hσ, huv]
        rw [show p • u + q • v = (p - σ * q) • u + q • (σ • u + v) by module]
        exact ih _ (by omega) u _ hdet hu hv' _ _ le_rfl
      · have hdet : ((u + σ • v).1 * v.2 - (u + σ • v).2 * v.1).natAbs = 1 := by
          convert huv using 2
          simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          ring
        have hu' : g (u + σ • v) = 0 := by
          rw [gadd _ _ ?_, gsmul, hu, hv, smul_zero, add_zero]
          rw [show u.1 * (σ • v).2 - u.2 * (σ • v).1 = σ * (u.1 * v.2 - u.2 * v.1) by
            simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring, Int.natAbs_mul, hσ, huv]
        rw [show p • u + q • v = p • (u + σ • v) + (q - σ * p) • v by module]
        exact ih _ (by omega) _ v hdet hu' hv _ _ le_rfl
  have h := key _ (1, 0) (0, 1) (by simp) (by simp [g]) (by simp [g]) v.1 v.2 le_rfl
  rw [show v.1 • ((1, 0) : ℤ × ℤ) + v.2 • ((0, 1) : ℤ × ℤ) = v by ext <;> simp] at h
  exact sub_eq_zero.1 h

variable {D Δ V : Type*} {K : DartSurface D Δ V}

/-- A multiple of a tight cycle is tight. -/
theorem IsTight.smul {F : D → ℤ} (ht : K.IsTight F) (k : ℤ) : K.IsTight (k • F) := by
  intro b hb hsupp hconf
  rcases eq_or_ne k 0 with rfl | hk
  · funext s; exact hsupp s (by simp)
  have h := ht (k • b) (hb.smul k) (fun s hs => by simp [hsupp s (by simp [hs])]) fun s => by
    have := hconf s
    simp only [Pi.smul_apply, smul_eq_mul] at this ⊢
    linarith
  funext s
  simpa [hk] using congrFun h s

section Parts

variable {H : Type*} [DecidableEq H] (cz : Δ → H)

/-- A function on the darts kept on one part of the surface only. -/
def onPart (K : DartSurface D Δ V) (h : H) (F : D → ℤ) (s : D) : ℤ :=
  if cz (K.tri s) = h then F s else 0

variable {cz} (hcz : ∀ s, cz (K.tri (K.glue s)) = cz (K.tri s))

include hcz in
/-- A cycle kept on one part is a cycle. -/
theorem IsCycle.onPart {F : D → ℤ} (hF : K.IsCycle F) (h : H) : K.IsCycle (K.onPart cz h F) := by
  refine ⟨fun s => ?_, fun s => ?_⟩
  · simp only [DartSurface.onPart, hcz, hF.glue]
    split_ifs <;> simp
  · simp only [DartSurface.onPart, K.tri_next]
    split_ifs
    · exact hF.tri s
    · rfl

include hcz in
/-- A boundary kept on one part is a boundary. -/
theorem IsBoundary.onPart {F : D → ℤ} (hF : K.IsBoundary F) (h : H) :
    K.IsBoundary (K.onPart cz h F) := by
  classical
  obtain ⟨u, hu⟩ := hF
  have hvert : ∀ a b, K.vert a = K.vert b → cz (K.tri a) = cz (K.tri b) := fun a b hab => by
    have h' := K.vert_connected a b hab
    clear hab
    induction h' with
    | rel x y hxy => subst hxy; simp [K.tri_next, hcz]
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  refine ⟨fun v => if cz (K.tri (Function.surjInv K.vert_surjective v)) = h then u v else 0,
    fun s => ?_⟩
  have e : ∀ c, cz (K.tri (Function.surjInv K.vert_surjective (K.vert c))) = cz (K.tri c) :=
    fun c => hvert _ _ (Function.surjInv_eq K.vert_surjective _)
  simp only [DartSurface.onPart, flux, e, K.tri_next, hu s]
  split_ifs <;> simp

/-- A tight cycle is tight on every part. -/
theorem IsTight.onPart {F : D → ℤ} (ht : K.IsTight F) (h : H) :
    K.IsTight (K.onPart cz h F) := by
  intro b hb hsupp hconf
  refine ht b hb (fun s hs => hsupp s (by simp [DartSurface.onPart, hs])) fun s => ?_
  have h1 := hconf s
  have h2 := hsupp s
  simp only [DartSurface.onPart] at h1 h2
  split_ifs at h1 h2
  · exact h1
  · simp [h2 rfl]

omit [DecidableEq H] in
/-- Coherent turning does not see other triangles. -/
theorem coherent_onPart [DecidableEq H] (F : D → ℤ) (h : H) :
    K.coherent (K.onPart cz h F) = K.onPart cz h (K.coherent F) := by
  funext s
  simp only [coherent, DartSurface.onPart, K.tri_next]
  split_ifs <;> simp [cornerFlow]

end Parts

variable [Fintype D]

/-- The pairing of cycles, antisymmetric. -/
theorem IsCycle.sum_coherent_mul_comm {F G : D → ℤ} (hF : K.IsCycle F) (hG : K.IsCycle G) :
    ∑ s, K.coherent F s * G s = -∑ s, K.coherent G s * F s := by
  have := sum_mul_flux (K := K) (K.coherent F) (K.coherent G)
  rwa [hG.flux_coherent, hF.flux_coherent] at this

/-- A cycle pairs to zero with a boundary. -/
theorem IsCycle.sum_coherent_mul_eq_zero {F b : D → ℤ} (hF : K.IsCycle F) (hb : K.IsBoundary b) :
    ∑ s, K.coherent F s * b s = 0 := by
  obtain ⟨u, hu⟩ := hb
  rw [show b = K.flux fun c => u (K.vert c) from funext hu, sum_mul_flux, hF.flux_coherent,
    hF.sum_vertex_mul, neg_zero]

/-- The pairing of two combinations of two cycles, up to boundaries, is their determinant times
that of the two. -/
theorem sum_coherent_mul_eq_det {μ lam F G : D → ℤ} (hμ : K.IsCycle μ) (hlam : K.IsCycle lam)
    (hF : K.IsCycle F) {p q r t : ℤ}
    (hFb : K.IsBoundary (F - (p • μ + q • lam))) (hGb : K.IsBoundary (G - (r • μ + t • lam))) :
    ∑ s, K.coherent F s * G s = (p * t - q * r) * ∑ s, K.coherent μ s * lam s := by
  have hexp : ∀ {X Y : D → ℤ} {i j : ℤ}, K.IsCycle X → K.IsBoundary (Y - (i • μ + j • lam)) →
      ∑ s, K.coherent X s * Y s =
        i * ∑ s, K.coherent X s * μ s + j * ∑ s, K.coherent X s * lam s := by
    intro X Y i j hX hY
    have := hX.sum_coherent_mul_eq_zero hY
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_sub, mul_add,
      sum_sub_distrib, sum_add_distrib, mul_left_comm _ i, mul_left_comm _ j, ← mul_sum] at this
    linarith
  have h0 : ∀ {X : D → ℤ}, K.IsCycle X → ∑ s, K.coherent X s * X s = 0 := fun hX => by
    have := hX.sum_coherent_mul_comm hX
    omega
  rw [hexp hF hGb, hF.sum_coherent_mul_comm hμ, hF.sum_coherent_mul_comm hlam, hexp hμ hFb,
    hexp hlam hFb, hlam.sum_coherent_mul_comm hμ, h0 hμ, h0 hlam]
  ring

/-- A tight cycle that bounds nothing runs along a connected one, inside any family of classes
that contains the parts pairing to zero with its members. -/
theorem exists_connected_sub (Good : (D → ℤ) → Prop) {G : D → ℤ} (hG : K.IsCycle G)
    (ht : K.IsTight G) (hnb : ¬K.IsBoundary G) (hGood : Good G)
    (hclosed : ∀ F b, K.IsCycle F → ¬K.IsBoundary F → Good F → K.IsCycle b → ¬K.IsBoundary b →
      (∀ s, (0 ≤ F s → 0 ≤ b s ∧ b s ≤ F s) ∧ (F s ≤ 0 → F s ≤ b s ∧ b s ≤ 0)) →
      (∀ s, G s = 0 → b s = 0) → ∑ s, K.coherent F s * b s = 0 → Good b) :
    ∃ F, ∃ hF : K.IsCycle F, K.IsTight F ∧ ¬K.IsBoundary F ∧ (coherentCurves hF).IsConnected ∧
      (∀ s, G s = 0 → F s = 0) ∧ Good F := by
  classical
  let Below : (D → ℤ) → Prop := fun F =>
    ∀ s, (0 ≤ G s → 0 ≤ F s ∧ F s ≤ G s) ∧ (G s ≤ 0 → G s ≤ F s ∧ F s ≤ 0)
  have hex : ∃ n, ∃ F, K.IsCycle F ∧ ¬K.IsBoundary F ∧ Below F ∧ Good F ∧
      ∑ s, (F s).natAbs = n :=
    ⟨_, G, hG, hnb, fun s => by omega, hGood, rfl⟩
  obtain ⟨F, hF, hFnb, hbelow, hFGood, hsize⟩ := Nat.find_spec hex
  have hsupp : ∀ s, G s = 0 → F s = 0 := fun s hs => by have := hbelow s; omega
  have htF : K.IsTight F := fun b hb hbs hconf => by
    refine ht b hb (fun s hs => hbs s (hsupp s hs)) fun s => ?_
    have h1 := hbelow s
    rcases eq_or_ne (F s) 0 with h0 | h0
    · simp [hbs s h0]
    · rcases le_total 0 (G s) with hg | hg
      · exact mul_nonneg hg (by
          have := h1.1 hg
          exact (mul_nonneg_iff_of_pos_left (by omega : 0 < F s)).1 (hconf s))
      · exact mul_nonneg_of_nonpos_of_nonpos hg (by
          have := h1.2 hg
          rcases mul_nonneg_iff.1 (hconf s) with h' | h' <;> omega)
  refine ⟨F, hF, htF, hFnb, fun a x ha hx => ?_, hsupp, hFGood⟩
  by_contra hax
  set A := coherentCurves hF
  set n := componentValue A a with hn
  set b := crossingFlux A n n with hb
  have hn01 : ∀ p, 0 ≤ n p ∧ n p ≤ 1 := fun p => by
    simp only [hn, componentValue]; split_ifs <;> omega
  have hfit := componentValue_fit A a
  have hbc : K.IsCycle b := isCycle_crossingFlux A hfit fun _ _ _ => rfl
  have hbb : ∀ s, (0 ≤ F s → 0 ≤ b s ∧ b s ≤ F s) ∧ (F s ≤ 0 → F s ≤ b s ∧ b s ≤ 0) :=
    crossingFlux_mem hF hn01 hn01
  have hpair : ∑ s, K.coherent F s * b s = 0 := by
    have := sum_turn_mul_crossingFlux A n n 0 hfit (fun _ _ _ => rfl) (fun s h => absurd rfl h)
      fun s => by simp [cornerGain]
    simpa [A, turn_coherentCurves] using this
  have hval : ∀ p : D × ℕ, p.2 < (A.arcs p.1).length →
      (n p = 1 → 0 < b (arcEnd A p true).1) ∧
        (n p = 0 → b (arcEnd A p true).1 < F (arcEnd A p true).1) := fun p hp => by
    obtain ⟨h1, h2, h3⟩ := arcEnd_spec A hp true
    set s := (arcEnd A p true).1 with hs
    have hd := crossingDir_coherentCurves hF h1
    rw [h3, eq_comm, decide_eq_true_eq] at hd
    have hv : ∀ j ∈ range (A.counts.sideLen s),
        crossingValue A n n s j = n (crossingArc A s j) := fun j hj => by
      rw [crossingValue, crossingDir_coherentCurves hF (mem_range.1 hj), decide_eq_true hd,
        if_pos rfl]
    have hbs : b s = ∑ j ∈ range (A.counts.sideLen s), n (crossingArc A s j) :=
      sum_congr rfl hv
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [hbs]
      exact sum_pos' (fun j _ => (hn01 _).1)
        ⟨_, mem_range.2 h1, by rw [h2, h]; exact one_pos⟩
    · rw [hbs]
      refine (sum_lt_sum (g := fun _ => (1 : ℤ)) (fun j _ => (hn01 _).2)
        ⟨_, mem_range.2 h1, by rw [h2, h]; exact one_pos⟩).trans_eq ?_
      rw [sum_const, card_range, sideLen_coherentCurves]
      simp [abs_of_pos hd]
  have hbnb : ¬K.IsBoundary b := fun h => by
    have h0 := htF b h (fun s hs => by
      have : (0 ≤ b s ∧ b s ≤ F s) := (hbb s).1 hs.ge
      omega) fun s => by
      rcases le_total 0 (F s) with h' | h'
      · exact mul_nonneg h' ((hbb s).1 h').1
      · exact mul_nonneg_of_nonpos_of_nonpos h' ((hbb s).2 h').2
    have := (hval a ha).1 (if_pos (.refl _))
    rw [h0] at this
    exact lt_irrefl _ this
  have hlt : (b (arcEnd A x true).1).natAbs < (F (arcEnd A x true).1).natAbs := by
    have h1 := (hval x hx).2 (if_neg hax)
    have h2 : 0 ≤ F (arcEnd A x true).1 ∨ F (arcEnd A x true).1 ≤ 0 := le_total _ _
    have := hbb (arcEnd A x true).1
    omega
  refine Nat.find_min hex (m := ∑ s, (b s).natAbs) (hsize ▸ sum_lt_sum (fun s _ => ?_)
    ⟨_, mem_univ _, hlt⟩) ⟨b, hbc, hbnb, fun s => ?_,
      hclosed F b hF hFnb hFGood hbc hbnb hbb ?_ hpair, rfl⟩
  · have := hbb s
    have := hbelow s
    omega
  · intro s hs
    have := hbb s
    have := hsupp s hs
    omega
  · have := hbb s
    omega

variable [Fintype Δ] [Fintype V]

open Classical in
/-- The turning of essential curves in the class of a cycle, modulo balanced weights. -/
def classTurning (K : DartSurface D Δ V) (F : D → ℤ) : (D → ℤ) ⧸ balanced K :=
  if h : K.IsCycle F then QuotientAddGroup.mk (K.coherent (exists_tight h).choose) else 0

variable [DecidableEq D] [DecidableEq Δ] [DecidableEq V] (hflat : K.IsFlat)

include hflat

/-- Essential curves of the class have its turning. -/
theorem mk_turn_eq_classTurning {A : K.Curves} (hA : A.IsEssential) {F : D → ℤ}
    (hF : K.IsCycle F) (h : K.IsBoundary (K.flux A.turn - F)) :
    (QuotientAddGroup.mk A.turn : (D → ℤ) ⧸ balanced K) = K.classTurning F := by
  obtain ⟨hG, hGF, htG⟩ := (exists_tight hF).choose_spec
  rw [classTurning, dif_pos hF, QuotientAddGroup.eq, ← turn_coherentCurves hG]
  have hB : K.IsBoundary (K.flux (coherentCurves hG).turn - K.flux A.turn) := by
    rw [turn_coherentCurves, hG.flux_coherent]
    simpa using hGF.sub h
  simpa [sub_eq_neg_add] using turn_sub_mem_balanced hflat hA (htG.isEssential hG) hB

/-- A tight cycle of the class has its turning. -/
theorem mk_coherent_eq_classTurning {F G : D → ℤ} (hF : K.IsCycle F) (hG : K.IsCycle G)
    (ht : K.IsTight G) (h : K.IsBoundary (G - F)) :
    (QuotientAddGroup.mk (K.coherent G) : (D → ℤ) ⧸ balanced K) = K.classTurning F := by
  rw [← turn_coherentCurves hG]
  refine mk_turn_eq_classTurning hflat (ht.isEssential hG) hF ?_
  rwa [turn_coherentCurves, hG.flux_coherent]

/-- The turning depends only on the class. -/
theorem classTurning_congr {F F' : D → ℤ} (hF : K.IsCycle F) (hF' : K.IsCycle F')
    (h : K.IsBoundary (F - F')) : K.classTurning F = K.classTurning F' := by
  obtain ⟨G, hG, hGF, htG⟩ := exists_tight hF
  rw [← mk_coherent_eq_classTurning hflat hF hG htG hGF,
    ← mk_coherent_eq_classTurning hflat hF' hG htG (by simpa using hGF.add h)]

/-- The turning of a multiple. -/
theorem classTurning_smul {F : D → ℤ} (hF : K.IsCycle F) (k : ℤ) :
    K.classTurning (k • F) = k • K.classTurning F := by
  obtain ⟨G, hG, hGF, htG⟩ := exists_tight hF
  rw [← mk_coherent_eq_classTurning hflat hF hG htG hGF,
    ← mk_coherent_eq_classTurning hflat (hF.smul k) (hG.smul k) (htG.smul k)
      (by simpa [smul_sub] using hGF.smul k), coherent_smul]
  exact QuotientAddGroup.mk_zsmul _ _ _

variable {H : Type*} [DecidableEq H] [Fintype H] {cz : Δ → H}
  (hcz : ∀ s, cz (K.tri (K.glue s)) = cz (K.tri s))

include hcz

/-- The turning adds over the parts of the surface. -/
theorem classTurning_eq_sum_onPart {F : D → ℤ} (hF : K.IsCycle F) :
    K.classTurning F = ∑ h, K.classTurning (K.onPart cz h F) := by
  obtain ⟨G, hG, hGF, htG⟩ := exists_tight hF
  have hpart : ∀ h, K.classTurning (K.onPart cz h F) =
      QuotientAddGroup.mk (K.coherent (K.onPart cz h G)) := fun h =>
    (mk_coherent_eq_classTurning hflat (hF.onPart hcz h) (hG.onPart hcz h) (htG.onPart h) (by
      have := hGF.onPart hcz h
      rwa [show K.onPart cz h (G - F) = K.onPart cz h G - K.onPart cz h F from funext fun s => by
        simp only [onPart, Pi.sub_apply]; split_ifs <;> simp] at this)).symm
  rw [← mk_coherent_eq_classTurning hflat hF hG htG hGF]
  simp only [hpart]
  rw [← QuotientAddGroup.mk_sum]
  refine congrArg _ (funext fun s => ?_)
  rw [Finset.sum_apply]
  simp [coherent_onPart, onPart]

/-- **Linearity on one part:** with a basis of the classes on the part, the turning is linear. -/
theorem classTurning_smul_add_smul {h : H} {μ lam : D → ℤ} (hμ : K.IsCycle μ)
    (hlam : K.IsCycle lam) (hμh : ∀ s, cz (K.tri s) ≠ h → μ s = 0)
    (hlamh : ∀ s, cz (K.tri s) ≠ h → lam s = 0)
    (hspan : ∀ F, K.IsCycle F → (∀ s, cz (K.tri s) ≠ h → F s = 0) →
      ∃! c : ℤ × ℤ, K.IsBoundary (F - (c.1 • μ + c.2 • lam)))
    (p q : ℤ) :
    K.classTurning (p • μ + q • lam) = p • K.classTurning μ + q • K.classTurning lam := by
  set comb : ℤ × ℤ → D → ℤ := fun c => c.1 • μ + c.2 • lam with hcomb
  have hc : ∀ c, K.IsCycle (comb c) := fun c => (hμ.smul _).add (hlam.smul _)
  have hch : ∀ c s, cz (K.tri s) ≠ h → comb c s = 0 := fun c s hs => by
    simp [hcomb, hμh s hs, hlamh s hs]
  have hsmul : ∀ (k : ℤ) c, comb (k • c) = k • comb c := fun k c => by
    simp only [hcomb, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_smul, smul_add]
  have hinj : ∀ c c', K.IsBoundary (comb c - comb c') → c = c' := fun c c' hb =>
    (hspan _ (hc c) (hch c)).unique (by simpa [hcomb] using IsBoundary.zero (K := K)) hb
  have hnb : ∀ c, c ≠ 0 → ¬K.IsBoundary (comb c) := fun c hne hb =>
    hne (hinj c 0 (by simpa [hcomb] using hb))
  have heven : Even (∑ s, K.coherent μ s * lam s) := by
    have := even_sum_mul_flux (K := K) (a := K.coherent μ) (b := K.coherent lam)
      (by rwa [hμ.flux_coherent]) (by rwa [hlam.flux_coherent])
    rwa [hlam.flux_coherent] at this
  set P := ∑ s, K.coherent μ s * lam s with hPdef
  have hdet : ∀ {F G : D → ℤ} {c c' : ℤ × ℤ}, K.IsCycle F → K.IsCycle G →
      K.IsBoundary (F - comb c) → K.IsBoundary (G - comb c') →
      ∑ s, K.coherent F s * G s = (c.1 * c'.2 - c.2 * c'.1) * P :=
    fun hF _ h1 h2 => sum_coherent_mul_eq_det hμ hlam hF h1 h2
  -- a connected curve on the part is crossed once by a curve of the part
  have hsplice : ∀ (F : D → ℤ) (hF : K.IsCycle F), K.IsTight F → ¬K.IsBoundary F →
      (coherentCurves hF).IsConnected → (∀ s, cz (K.tri s) ≠ h → F s = 0) →
      ∃ y, K.IsCycle y ∧ (∀ s, cz (K.tri s) ≠ h → y s = 0) ∧ ∑ s, K.coherent F s * y s = 2 ∧
        ∀ k : ℤ, K.classTurning (y + k • F) = K.classTurning y + k • K.classTurning F := by
    intro F hF htF hFnb hconn hFh
    obtain ⟨y, hy, htwo, hline⟩ := exists_splice hF htF hconn hFnb
    have hyk : ∀ k : ℤ, (QuotientAddGroup.mk (K.coherent (y + k • F)) : (D → ℤ) ⧸ balanced K) =
        K.classTurning (y + k • F) := fun k => by
      rw [← turn_coherentCurves (hy.add (hF.smul k))]
      refine mk_turn_eq_classTurning hflat (by convert (hline k).1) (hy.add (hF.smul k)) ?_
      rw [turn_coherentCurves, (hy.add (hF.smul k)).flux_coherent, sub_self]
      exact IsBoundary.zero
    have hwhole : ∀ k : ℤ, K.classTurning (y + k • F) = K.classTurning y + k • K.classTurning F :=
        fun k => by
      have h0 := hyk 0
      rw [zero_smul, add_zero] at h0
      rw [← hyk, ← h0, ← mk_coherent_eq_classTurning hflat hF hF htF
          (by simpa using IsBoundary.zero (K := K)), ← QuotientAddGroup.mk_zsmul,
        ← QuotientAddGroup.mk_add, QuotientAddGroup.eq]
      rw [show -K.coherent (y + k • F) + (K.coherent y + k • K.coherent F) =
        -(K.coherent (y + k • F) - K.coherent y - k • K.coherent F) by abel]
      exact neg_mem (hline k).2
    refine ⟨K.onPart cz h y, hy.onPart hcz h, fun s hs => if_neg hs, ?_, fun k => ?_⟩
    · rw [← htwo]
      refine sum_congr rfl fun s _ => ?_
      unfold onPart
      split_ifs with hs
      · rfl
      · simp [coherent, cornerFlow, hFh (K.next s) (by rwa [K.tri_next]),
          hFh (K.next (K.next s)) (by rwa [K.tri_next, K.tri_next])]
    · have e : ∀ h', K.onPart cz h' (y + k • F) =
          if h' = h then K.onPart cz h y + k • F else K.onPart cz h' y := fun h' => by
        funext s
        split_ifs with hh
        · subst hh
          simp only [onPart, Pi.add_apply, Pi.smul_apply]
          split_ifs with hs
          · rfl
          · simp [hFh s hs]
        · simp only [onPart, Pi.add_apply, Pi.smul_apply]
          split_ifs with hs
          · simp [hFh s (fun hs' => hh (hs.symm.trans hs'))]
          · rfl
      have h1 := hwhole k
      rw [classTurning_eq_sum_onPart hflat hcz (hy.add (hF.smul k)),
        classTurning_eq_sum_onPart hflat hcz hy] at h1
      simp only [e] at h1
      rw [← add_sum_erase univ (fun h' => K.classTurning (if h' = h then _ else _)) (mem_univ h),
        ← add_sum_erase univ (fun h' => K.classTurning (K.onPart cz h' y)) (mem_univ h),
        if_pos rfl, sum_congr rfl fun h' hh => by rw [if_neg (mem_erase.1 hh).1],
        add_right_comm] at h1
      exact add_right_cancel h1
  have htightrep : ∀ c, ∃ G, K.IsCycle G ∧ K.IsTight G ∧ K.IsBoundary (G - comb c) ∧
      ∀ s, cz (K.tri s) ≠ h → G s = 0 := fun c => by
    obtain ⟨G, hG, hGc, htG⟩ := exists_tight (hc c)
    refine ⟨K.onPart cz h G, hG.onPart hcz h, htG.onPart h, ?_, fun s hs => if_neg hs⟩
    have := hGc.onPart hcz h
    rwa [show K.onPart cz h (G - comb c) = K.onPart cz h G - comb c from funext fun s => by
      simp only [onPart, Pi.sub_apply]
      split_ifs with hs
      · rfl
      · simp [hch c s hs]] at this
  have hP0 : P ≠ 0 := by
    obtain ⟨G, hG, htG, hGc, hGh⟩ := htightrep (1, 0)
    obtain ⟨F, hF, htF, hFnb, hconn, hFG, -⟩ := exists_connected_sub (fun _ => True) hG htG
      (fun hb => hnb (1, 0) (by simp) (by simpa using hb.sub hGc)) trivial
      fun _ _ _ _ _ _ _ _ _ _ => trivial
    have hFh : ∀ s, cz (K.tri s) ≠ h → F s = 0 := fun s hs => hFG s (hGh s hs)
    obtain ⟨y, hy, hyh, htwo, -⟩ := hsplice F hF htF hFnb hconn hFh
    obtain ⟨c, hFc, -⟩ := hspan F hF hFh
    obtain ⟨c', hyc, -⟩ := hspan y hy hyh
    intro hP
    rw [hdet hF hy hFc hyc, hP, mul_zero] at htwo
    exact absurd htwo (by norm_num)
  have hadd : ∀ u v : ℤ × ℤ, (u.1 * v.2 - u.2 * v.1).natAbs = 1 →
      K.classTurning (comb (u + v)) = K.classTurning (comb u) + K.classTurning (comb v) := by
    intro u v huv
    set ε := u.1 * v.2 - u.2 * v.1 with hεdef
    have hε2 : ε * ε = 1 := by rcases Int.natAbs_eq_iff.1 huv with e | e <;> rw [e] <;> rfl
    have hu0 : u ≠ 0 := by rintro rfl; simp [hεdef] at huv
    obtain ⟨G, hG, htG, hGc, hGh⟩ := htightrep u
    obtain ⟨F, hF, htF, hFnb, hconn, hFG, i, hFi⟩ := exists_connected_sub
      (fun F => ∃ i : ℤ, K.IsBoundary (F - comb (i • u))) hG htG
      (fun hb => hnb u hu0 (by simpa using hb.sub hGc)) ⟨1, by rwa [one_smul]⟩
      (by
        rintro F b hF hFnb ⟨i, hFi⟩ hb - - hbG hpair
        obtain ⟨c, hbc, -⟩ := hspan b hb fun s hs => hbG s (hGh s hs)
        rw [hdet hF hb hFi hbc] at hpair
        have hi : i ≠ 0 := by
          rintro rfl
          exact hFnb (by simpa [hcomb] using hFi)
        have h0 : u.1 * c.2 - u.2 * c.1 = 0 := by
          have h1 := (mul_eq_zero.1 hpair).resolve_right hP0
          simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1
          have h2 : i * (u.1 * c.2 - u.2 * c.1) = 0 := by linear_combination h1
          exact (mul_eq_zero.1 h2).resolve_left hi
        refine ⟨ε * (c.1 * v.2 - c.2 * v.1), ?_⟩
        rw [show (ε * (c.1 * v.2 - c.2 * v.1)) • u = c from ?_]
        · exact hbc
        · ext
          · simp only [Prod.smul_fst, smul_eq_mul]
            linear_combination c.1 * hε2 - ε * v.1 * h0 + ε * c.1 * hεdef.symm
          · simp only [Prod.smul_snd, smul_eq_mul]
            linear_combination c.2 * hε2 - ε * v.2 * h0 + ε * c.2 * hεdef.symm)
    have hFh : ∀ s, cz (K.tri s) ≠ h → F s = 0 := fun s hs => hFG s (hGh s hs)
    obtain ⟨y, hy, hyh, htwo, hline⟩ := hsplice F hF htF hFnb hconn hFh
    obtain ⟨w, hyw, -⟩ := hspan y hy hyh
    set δ := u.1 * w.2 - u.2 * w.1 with hδdef
    rw [hdet hF hy hFi hyw] at htwo
    obtain ⟨m, hm⟩ := heven
    have hunit : i * δ * m = 1 := by
      rw [hm] at htwo
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at htwo
      have : 2 * (i * δ * m) = 2 := by rw [hδdef]; linear_combination htwo
      omega
    obtain ⟨⟨hi', hδ'⟩, -⟩ : (IsUnit i ∧ IsUnit δ) ∧ IsUnit m := by
      rw [← IsUnit.mul_iff, ← IsUnit.mul_iff, hunit]
      exact isUnit_one
    have hiu := Int.isUnit_mul_self hi'
    have hδu := Int.isUnit_mul_self hδ'
    have hclass : ∀ {X : D → ℤ} {c : ℤ × ℤ}, K.IsCycle X → K.IsBoundary (X - comb c) →
        K.classTurning X = K.classTurning (comb c) := fun hX hb =>
      classTurning_congr hflat hX (hc _) hb
    -- linear on the line through `w`
    have hlineu : ∀ k : ℤ, K.classTurning (comb (w + k • u)) =
        K.classTurning (comb w) + k • K.classTurning (comb u) := fun k => by
      have h1 := hline (k * i)
      have e : K.IsBoundary (y + (k * i) • F - comb (w + k • u)) := by
        have := hyw.add (hFi.smul (k * i))
        rw [hsmul] at this
        convert this using 1
        simp only [hcomb, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        rw [show i • (u.1 • μ + u.2 • lam) = (i * u.1) • μ + (i * u.2) • lam by module]
        funext s
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination (k * u.1 * μ s + k * u.2 * lam s) * hiu
      rw [hclass (hy.add (hF.smul _)) e, hclass hy hyw, hclass hF hFi, hsmul,
        classTurning_smul hflat (hc u), smul_smul, mul_assoc, hiu, mul_one] at h1
      exact h1
    -- `v` is `± w` plus a multiple of `u`
    set c := δ * ε
    set k := δ * (v.1 * w.2 - v.2 * w.1)
    have hv : v = c • w + k • u := by
      ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, c, k, hεdef]
        linear_combination (-v.1) * hδu + v.1 * δ * hδdef
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, c, k, hεdef]
        linear_combination (-v.2) * hδu + v.2 * δ * hδdef
    have hc2 : c * c = 1 := by
      simp only [c]
      linear_combination ε * ε * hδu + hε2
    have hval : ∀ j : ℤ, K.classTurning (comb (c • w + j • u)) =
        c • K.classTurning (comb w) + j • K.classTurning (comb u) := fun j => by
      rw [show c • w + j • u = c • (w + (c * j) • u) by
          rw [smul_add, smul_smul, ← mul_assoc, hc2, one_mul],
        hsmul, classTurning_smul hflat (hc _), hlineu, zsmul_add, smul_smul, ← mul_assoc, hc2,
        one_mul]
    rw [hv, hval, show u + (c • w + k • u) = c • w + (k + 1) • u by module, hval]
    module
  have := eq_smul_add_smul_of_unimodular (fun c => K.classTurning (comb c))
    (fun k c => by rw [hsmul, classTurning_smul hflat (hc c)]) hadd (p, q)
  simpa [hcomb] using this

end TuraevViro.DartSurface

end
