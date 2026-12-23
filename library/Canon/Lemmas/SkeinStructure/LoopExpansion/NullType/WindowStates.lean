/-
The trivial states of null claspers with the layers confined to windows.
-/
import Canon.Lemmas.Clasper.CoreArrangement
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.ClasperStates
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.ClasperLinking

/-!
# Layers confined to a window

In the trivial state a core at a node is lifted to its layer off the outer part of its slot.  The
crossings of two such cores only need the lift near the two crossings of the slots `0` and `2`,
so the lift can be confined to a window: the linear change of depth moves the cores through
pairwise disjoint knots, apart from the leaves and from everything outside the node.

## Main definitions

* `SkeinStructure.NullType.IsWindowBump`: the profiles of confined lifts.
* `SkeinStructure.NullType.blendCore`, `SkeinStructure.NullType.blendedCore`: the cores on the
  way from the layers to the window.

## Main results

* `SkeinStructure.NullType.exists_isotopicB_windowed`: the links of a state.
-/

open Set Function Real
open scoped Manifold ContDiff Topology
open Metric (sphere)

noncomputable section

namespace SkeinStructure.NullType

open Clasper

/-- A profile of a lift confined to a window in the plane of a node: smooth, between `0` and `1`,
`0` where the slots meet their leaves and at least `1 / 2` at the crossings of the cores at the
slots `0` and `2`. -/
structure IsWindowBump (c : ℂ → ℝ) : Prop where
  /-- The profile is smooth. -/
  smooth : ContDiff ℝ ∞ c
  /-- The profile lies between `0` and `1`. -/
  mem_Icc : ∀ z, c z ∈ Icc (0 : ℝ) 1
  /-- The profile vanishes at the far parts of the slots. -/
  eq_zero : ∀ (k : Fin 3) z, 11 / 5 ≤ ((starRingEnd ℂ) (slotDir k) * z).re → c z = 0
  /-- The profile is large at the crossings of the slots `0` and `2`. -/
  half_le : ∀ t t', slotDir 0 * (stdTube (t, 0)).2 = slotDir 2 * (stdTube (t', 0)).2 →
    1 / 2 ≤ c (slotDir 0 * (stdTube (t, 0)).2)

/-- The amount of the lift of the point `t` of the core at the slot `k`, at the time `u`. -/
def blendAmount (c : ℂ → ℝ) (u : ℝ) (k : Fin 3) (t : ℝ) : ℝ :=
  (1 - u) * smoothTransition (10 * (17 / 10 - (stdTube (t, 0)).2.re)) +
    u * c (slotDir k * (stdTube (t, 0)).2)

/-- The core at the slot `k` on the way from its layer (`u = 0`) to the window (`u = 1`). -/
def blendCore (c : ℂ → ℝ) (u : ℝ) (k : Fin 3) (t : ℝ) : ℝ × ℂ :=
  slotRot k ((stdTube (t, 0)).1 + layer k * blendAmount c u k t, (stdTube (t, 0)).2)

/-- At the end the core is lifted by the profile at its own place. -/
theorem blendCore_one (c : ℂ → ℝ) (k : Fin 3) (t : ℝ) :
    blendCore c 1 k t = ((slotRot k (stdTube (t, 0))).1 +
      layer k * c (slotRot k (stdTube (t, 0))).2, (slotRot k (stdTube (t, 0))).2) := by
  simp [blendCore, blendAmount, slotRot]

/-- At the start the core is in its layer. -/
theorem blendCore_zero (c : ℂ → ℝ) (k : Fin 3) (t : ℝ) :
    blendCore c 0 k t = layeredTube k (t, 0) := by
  simp [blendCore, blendAmount, layeredTube, liftHeight]

/-- The amount lies between `0` and `1`. -/
theorem blendAmount_mem {c : ℂ → ℝ} (hc : IsWindowBump c) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (k : Fin 3) (t : ℝ) : blendAmount c u k t ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨c0, c1⟩ := hc.mem_Icc (slotDir k * (stdTube (t, 0)).2)
  have h0 := smoothTransition.nonneg (10 * (17 / 10 - (stdTube (t, 0)).2.re))
  have h1 := smoothTransition.le_one (10 * (17 / 10 - (stdTube (t, 0)).2.re))
  obtain ⟨u0, u1⟩ := hu
  constructor <;> simp only [blendAmount] <;> nlinarith

/-- The cores on the way stay in the domain of the node. -/
theorem blendCore_mem_nodeDomain {c : ℂ → ℝ} (hc : IsWindowBump c) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (k : Fin 3) (t : ℝ) : blendCore c u k t ∈ nodeDomain := by
  refine mk_mem_nodeDomain (layeredTube_mem_nodeDomain k t (w := 0) (by simp)).1 ?_
  show |(stdTube (t, 0)).1 + layer k * blendAmount c u k t| < 1
  have h := abs_le.1 (abs_stdTube_core_fst_le t)
  obtain ⟨a0, a1⟩ := blendAmount_mem hc hu k t
  have hl := abs_le.1 (abs_layer_le k)
  rw [abs_lt]
  constructor <;> nlinarith

/-- Where the circles of two consecutive slots cross, the first core passes over the second. -/
theorem core_height_lt {k : Fin 3} {t t' : ℝ}
    (h : slotDir k * (stdTube (t, 0)).2 = slotDir (k + 1) * (stdTube (t', 0)).2) :
    (stdTube (t', 0)).1 < (stdTube (t, 0)).1 := by
  have a := (wallLevel_false_eq_zero_iff k _).2 ⟨t, rfl⟩
  have b := (wallLevel_false_eq_zero_iff (k + 1) _).2 ⟨t', rfl⟩
  have hz : (slotRot k (stdTube (t, 0))).2 = (slotRot (k + 1) (stdTube (t', 0))).2 := h
  have hre : (wallLevel (k + 1, false) (slotRot k (stdTube (t, 0)))).re = 0 := by
    rw [re_wallLevel_false, hz, ← re_wallLevel_false, b, Complex.zero_re]
  have hlt := im_wallLevel_lt_of_re_eq_zero (p := slotRot k (stdTube (t, 0)))
    (by rw [a, Complex.zero_re]) hre
  have e : (wallLevel (k + 1, false) (slotRot k (stdTube (t, 0)))).im =
      (stdTube (t, 0)).1 - (stdTube (t', 0)).1 +
        (wallLevel (k + 1, false) (slotRot (k + 1) (stdTube (t', 0)))).im := by
    simp only [wallLevel_false, coreLevel]
    simp only [slotRot] at hz ⊢
    rw [hz]
    ring
  rw [a, Complex.zero_im, e, b, Complex.zero_im] at hlt
  linarith

/-- Two cores on the way at different slots do not meet. -/
theorem blendCore_ne {c : ℂ → ℝ} (hc : IsWindowBump c) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    {j k : Fin 3} (hjk : j ≠ k) (t t' : ℝ) : blendCore c u j t ≠ blendCore c u k t' := by
  intro heq
  have hz : slotDir j * (stdTube (t, 0)).2 = slotDir k * (stdTube (t', 0)).2 :=
    (congrArg Prod.snd heq :)
  have hh : (stdTube (t, 0)).1 + layer j * blendAmount c u j t =
      (stdTube (t', 0)).1 + layer k * blendAmount c u k t' := (congrArg Prod.fst heq :)
  have hT : ∀ {a b : Fin 3} {s s' : ℝ}, a ≠ b →
      slotDir a * (stdTube (s, 0)).2 = slotDir b * (stdTube (s', 0)).2 →
        smoothTransition (10 * (17 / 10 - (stdTube (s, 0)).2.re)) = 1 := by
    intro a b s s' hab e
    have h := re_squeezed_le hab (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc (0 : ℝ) 1) s'
      (w := 0) (by simp)
    rw [slotSqueeze_zero, ← e, ← mul_assoc, Complex.conj_mul', norm_slotDir] at h
    simp only [Complex.ofReal_one, one_pow, one_mul] at h
    exact smoothTransition.one_of_one_le (by linarith)
  have hA : blendAmount c u j t = blendAmount c u k t' := by
    simp only [blendAmount, hT hjk hz, hT hjk.symm hz.symm, hz]
  rw [← hA] at hh
  obtain ⟨a0, a1⟩ := blendAmount_mem hc hu j t
  have b0 := abs_le.1 (abs_stdTube_core_fst_le t)
  have b1 := abs_le.1 (abs_stdTube_core_fst_le t')
  have h01 : ∀ {s s' : ℝ}, slotDir 0 * (stdTube (s, 0)).2 = slotDir 2 * (stdTube (s', 0)).2 →
      1 / 2 ≤ blendAmount c u 0 s := fun {s s'} e => by
    have := hc.half_le s s' e
    simp only [blendAmount, hT (by decide) e]
    nlinarith [hu.1, hu.2]
  fin_cases j <;> fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hjk hh hz hA a0 a1 <;>
    simp [layer] at hjk hh
  · have := core_height_lt (k := 0) hz
    linarith
  · have h2 : 1 / 2 ≤ blendAmount c u 0 t := h01 hz
    linarith
  · have := core_height_lt (k := 0) hz.symm
    linarith
  · have := core_height_lt (k := 1) hz
    linarith
  · have h2 : 1 / 2 ≤ blendAmount c u 2 t := hA ▸ h01 hz.symm
    linarith
  · have := core_height_lt (k := 1) hz.symm
    linarith

/-- A core on the way does not meet the cores of the clasps. -/
theorem blendCore_ne_clasp {c : ℂ → ℝ} (hc : IsWindowBump c) (u : ℝ)
    (k j : Fin 3) (b : Bool) (t t' : ℝ) :
    blendCore c u k t ≠ slotRot j (stdFlip b (stdTube (t', 0))) := by
  intro heq
  have hre : 11 / 5 ≤ (stdFlip b (stdTube (t', 0))).2.re := by
    obtain ⟨-, h2, -⟩ := stdTube_coords t' (0 : ℂ)
    have := Real.cos_le_one t'
    simp only [Complex.zero_re, zero_div, add_zero] at h2
    rw [stdFlip]
    split <;> simp <;> linarith
  have hz : slotDir k * (stdTube (t, 0)).2 = slotDir j * (stdFlip b (stdTube (t', 0))).2 :=
    (congrArg Prod.snd heq :)
  by_cases hjk : j = k
  · subst hjk
    have e := slotRot_injective j heq
    have e2 : (stdTube (t, 0)).2 = (stdFlip b (stdTube (t', 0))).2 :=
      (congrArg Prod.snd e :)
    have hA : blendAmount c u j t = 0 := by
      have hc0 : c (slotDir j * (stdTube (t, 0)).2) = 0 := hc.eq_zero j _ (by
        rw [← mul_assoc, Complex.conj_mul', norm_slotDir]
        simpa [e2] using hre)
      rw [blendAmount, hc0, smoothTransition.zero_of_nonpos (by rw [e2]; linarith)]
      ring
    rw [hA, mul_zero, add_zero, Prod.mk.eta] at e
    exact stdTube_ne_stdFlip_stdTube b t t' (by simp) (by simp) e
  · have h := re_squeezed_le hjk (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc (0 : ℝ) 1) t
      (w := 0) (by simp)
    rw [slotSqueeze_zero, hz, ← mul_assoc, Complex.conj_mul', norm_slotDir] at h
    simp only [Complex.ofReal_one, one_pow, one_mul] at h
    linarith

/-- The velocity of a core on the way does not vanish. -/
theorem mfderiv_blendCore_ne_zero (c : ℂ → ℝ) (hc : ContDiff ℝ ∞ c) (u : ℝ) (k : Fin 3) (t : ℝ) :
    MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℂ) (blendCore c u k) t ∧
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℂ) (blendCore c u k) t ≠ 0 := by
  have hs : ContDiff ℝ ∞ (blendCore c u k) := by
    have hstd : ContDiff ℝ ∞ fun s : ℝ => stdTube (s, 0) :=
      contDiff_stdTube.comp (contDiff_id.prodMk contDiff_const)
    have hre : ContDiff ℝ ∞ fun s : ℝ => (stdTube (s, 0)).2.re :=
      Complex.reCLM.contDiff.comp (contDiff_snd.comp hstd)
    refine (contDiff_slotRot k).comp (ContDiff.prodMk ((contDiff_fst.comp hstd).add
      (contDiff_const.mul ((contDiff_const.mul (smoothTransition.contDiff.comp
        (contDiff_const.mul (contDiff_const.sub hre)))).add (contDiff_const.mul
          (hc.comp (contDiff_const.mul (contDiff_snd.comp hstd))))))) (contDiff_snd.comp hstd))
  have hd : DifferentiableAt ℝ (blendCore c u k) t := hs.differentiable (by simp) t
  refine ⟨hd.mdifferentiableAt, ?_⟩
  rw [mfderiv_eq_fderiv]
  intro h0
  have h1 : HasDerivAt (fun s : ℝ => (blendCore c u k s).2) 0 t := by
    have h := (ContinuousLinearMap.snd ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt
    rwa [show deriv (blendCore c u k) t = 0 by rw [← fderiv_apply_one_eq_deriv, h0]; rfl,
      map_zero] at h
  have h2 : HasDerivAt (fun s : ℝ => (blendCore c u k s).2)
      (slotDir k * (((2 : ℝ) : ℂ) * (Complex.exp ((t : ℂ) * Complex.I) * Complex.I))) t := by
    have h := ((((hasDerivAt_id t).ofReal_comp.mul_const Complex.I).cexp.const_mul
      ((2 : ℝ) : ℂ)).const_add 1).const_mul (slotDir k)
    simpa [blendCore, slotRot, stdTube] using h
  have h3 := h1.unique h2
  simp [slotDir, Complex.exp_ne_zero, Complex.I_ne_zero] at h3

variable {m : ℕ} {M : Type*}

/-- The core `x` of the state of `S` on the way to the window: a core at a node outside `S` moves,
the others stay. -/
def blendedCore (c : ℂ → ℝ) (u : ℝ) (node : Fin m → ℝ × ℂ → M)
    (leaf : Fin m → Fin 3 → ℝ × ℂ → M) (S : Finset (Fin m)) (x : Fin m × Fin 3 × Bool) (t : ℝ) :
    M :=
  if x.2.2 = false ∧ x.1 ∉ S then node x.1 (blendCore c u x.2.1 t)
  else stateTubes node leaf S x (t, 0)

/-- At the start the cores are those of the state. -/
theorem blendedCore_zero (c : ℂ → ℝ) (node : Fin m → ℝ × ℂ → M)
    (leaf : Fin m → Fin 3 → ℝ × ℂ → M) (S : Finset (Fin m)) (x : Fin m × Fin 3 × Bool) (t : ℝ) :
    blendedCore c 0 node leaf S x t = stateTubes node leaf S x (t, 0) := by
  rw [blendedCore]
  split
  · rename_i h
    simp [stateTubes, stateTube, h.1, h.2, blendCore_zero]
  · rfl

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {U : Fin m → Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {node : Fin m → ℝ × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {leaf : Fin m → Fin 3 → ℝ × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {twist : Fin m → Fin 3 → Bool} {S : Finset (Fin m)} {c : ℂ → ℝ} {u : ℝ}

/-- The cores on the way lie in the sets of their claspers. -/
theorem blendedCore_mem (hc : IsWindowBump c) (hu : u ∈ Icc (0 : ℝ) 1)
    (hn : ∀ i, node i '' nodeDomain ⊆ U i ∧ ∀ k, leaf i k '' leafDomain ⊆ U i)
    (x : Fin m × Fin 3 × Bool) (t : ℝ) : blendedCore c u node leaf S x t ∈ U x.1 := by
  rw [blendedCore]
  split
  · exact (hn x.1).1 ⟨_, blendCore_mem_nodeDomain hc hu _ t, rfl⟩
  · exact stateTube_mem (hn x.1).1 (hn x.1).2 _ x.2 t (by simp)

/-- A core on the way does not meet a leaf. -/
theorem node_blendCore_ne_leaf (hc : IsWindowBump c) (hu : u ∈ Icc (0 : ℝ) 1)
    (hF : ∀ i, IsYFrame (Manifold.sphereOrientation 3) K.carrier (node i) (leaf i) (twist i))
    (i : Fin m) (k j : Fin 3) (t t' : ℝ) :
    node i (blendCore c u k t) ≠ leaf i j (stdTube (t', 0)) := by
  intro h
  obtain ⟨r, -, e1, e2⟩ := ((hF i).meet j _ (blendCore_mem_nodeDomain hc hu k t) _
    (stdTube_mem_leafDomain_of_norm_le_two t' (by simp)).1).1 h
  refine blendCore_ne_clasp hc u k j (twist i j) t t' (e1.trans ?_)
  rw [e2, stdFlip_stdFlip]

/-- The cores on the way are apart from one another. -/
theorem eq_of_blendedCore_eq (hc : IsWindowBump c) (hu : u ∈ Icc (0 : ℝ) 1)
    (hF : ∀ i, IsYFrame (Manifold.sphereOrientation 3) K.carrier (node i) (leaf i) (twist i))
    (hU : Pairwise fun i j => Disjoint (U i) (U j))
    (hn : ∀ i, node i '' nodeDomain ⊆ U i ∧ ∀ k, leaf i k '' leafDomain ⊆ U i)
    (hT : IsFramedTubes (Manifold.sphereOrientation 3) (stateTubes node leaf S))
    {x y : Fin m × Fin 3 × Bool} {s t : ℝ}
    (h : blendedCore c u node leaf S x s = blendedCore c u node leaf S y t) :
    x = y ∧ ∃ k : ℤ, s - t = k * (2 * π) := by
  have hi : x.1 = y.1 := by
    by_contra hne
    exact disjoint_left.1 (hU hne) (blendedCore_mem hc hu hn x s)
      (h ▸ blendedCore_mem hc hu hn y t)
  obtain ⟨i, k, b⟩ := x
  obtain ⟨i', k', b'⟩ := y
  obtain rfl : i = i' := hi
  by_cases hS : i ∈ S
  · simp only [blendedCore, hS, not_true_eq_false, and_false, if_false] at h
    obtain ⟨h1, -, h3⟩ := (hT.apply_eq_iff (by simp) (by simp)).1 h
    exact ⟨h1, exists_int_of_exp_mul_I_eq h3⟩
  cases b <;> cases b' <;> simp [blendedCore, hS] at h
  · have hb := (hF i).injOn_node (blendCore_mem_nodeDomain hc hu k s)
      (blendCore_mem_nodeDomain hc hu k' t) h
    by_cases hk : k = k'
    · subst hk
      refine ⟨rfl, exists_int_of_exp_mul_I_eq ?_⟩
      have e2 : slotDir k * (stdTube (s, 0)).2 = slotDir k * (stdTube (t, 0)).2 :=
        (congrArg Prod.snd hb :)
      simpa [stdTube] using mul_left_cancel₀ (slotDir_ne_zero k) e2
    · exact absurd hb (blendCore_ne hc hu hk s t)
  · exact absurd h (node_blendCore_ne_leaf hc hu hF i k k' s t)
  · exact absurd h.symm (node_blendCore_ne_leaf hc hu hF i k' k t s)
  · obtain ⟨h1, -, h3⟩ := (hT.apply_eq_iff (x := (i, k, true)) (x' := (i, k', true))
      (by simp) (by simp)).1 h
    exact ⟨h1, exists_int_of_exp_mul_I_eq h3⟩

/-- The cores on the way are smooth, jointly in the smoothed time. -/
theorem contMDiff_blendedCore (hc : IsWindowBump c)
    (hF : ∀ i, IsYFrame (Manifold.sphereOrientation 3) K.carrier (node i) (leaf i) (twist i))
    (hT : IsFramedTubes (Manifold.sphereOrientation 3) (stateTubes node leaf S))
    (x : Fin m × Fin 3 × Bool) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
      fun p : ℝ × ℝ => blendedCore c (smoothTransition p.1) node leaf S x p.2 := by
  by_cases hx : x.2.2 = false ∧ x.1 ∉ S
  · simp only [blendedCore, if_pos hx]
    have hstd : ContDiff ℝ ∞ fun p : ℝ × ℝ => stdTube (p.2, 0) :=
      contDiff_stdTube.comp (contDiff_snd.prodMk contDiff_const)
    have hre : ContDiff ℝ ∞ fun p : ℝ × ℝ => (stdTube (p.2, 0)).2.re :=
      Complex.reCLM.contDiff.comp (contDiff_snd.comp hstd)
    have hu : ContDiff ℝ ∞ fun p : ℝ × ℝ => smoothTransition p.1 :=
      smoothTransition.contDiff.comp contDiff_fst
    have hb : ContDiff ℝ ∞ fun p : ℝ × ℝ => blendCore c (smoothTransition p.1) x.2.1 p.2 :=
      (contDiff_slotRot _).comp (((contDiff_fst.comp hstd).add (contDiff_const.mul
        (((contDiff_const.sub hu).mul (smoothTransition.contDiff.comp
          (contDiff_const.mul (contDiff_const.sub hre)))).add (hu.mul (hc.smooth.comp
            (contDiff_const.mul (contDiff_snd.comp hstd))))))).prodMk (contDiff_snd.comp hstd))
    have hb' := hb.contMDiff
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at hb'
    exact (hF x.1).smooth_node.comp_contMDiff hb' fun p => blendCore_mem_nodeDomain hc
      ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩ _ p.2
  · simp only [blendedCore, if_neg hx]
    exact (hT.contMDiff_core x).comp contMDiff_snd

/-- The cores on the way have non-vanishing velocity. -/
theorem mfderiv_blendedCore_ne_zero (hc : IsWindowBump c) (hu : u ∈ Icc (0 : ℝ) 1)
    (hF : ∀ i, IsYFrame (Manifold.sphereOrientation 3) K.carrier (node i) (leaf i) (twist i))
    {n : ℕ} (e : Fin n ≃ Fin m × Fin 3 × Bool)
    (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1))
    (hL : ∀ i t, L i.succ t = stateTubes node leaf S (e i) (t, 0))
    (x : Fin m × Fin 3 × Bool) (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (blendedCore c u node leaf S x) t ≠ 0 := by
  by_cases hx : x.2.2 = false ∧ x.1 ∉ S
  · have e0 : blendedCore c u node leaf S x = fun s => node x.1 (blendCore c u x.2.1 s) :=
      funext fun s => if_pos hx
    have hp := blendCore_mem_nodeDomain hc hu x.2.1 t
    obtain ⟨hd, hd0⟩ := mfderiv_blendCore_ne_zero c hc.smooth u x.2.1 t
    rw [e0]
    exact mfderiv_comp_ne_zero_of_preservesAt ((hF x.1).preserves_node _ hp).2
      (((hF x.1).smooth_node.contMDiffAt (isOpen_nodeDomain.mem_nhds hp)).mdifferentiableAt
        (by simp)) hd hd0
  · have e0 : blendedCore c u node leaf S x = fun s => L (e.symm x).succ s :=
      funext fun s => by rw [hL, e.apply_symm_apply]; exact if_neg hx
    rw [e0]
    exact L.mfderiv_ne_zero _ t

/-- The cores on the way are closed. -/
theorem periodic_blendedCore
    (hT : IsFramedTubes (Manifold.sphereOrientation 3) (stateTubes node leaf S))
    (x : Fin m × Fin 3 × Bool) : Periodic (blendedCore c u node leaf S x) (2 * π) := fun t => by
  simp only [blendedCore, blendCore, blendAmount, stdTube_add_two_pi]
  split
  · rfl
  · exact hT.periodic x t (by simp)

/-- **The links of a state.**  The link of the knot and the cores of the state of `S` is isotopic
to the link of the knot and the cores with the lifts of the trivial states confined to windows. -/
theorem exists_isotopicB_windowed (hc : IsWindowBump c)
    (hF : ∀ i, IsYFrame (Manifold.sphereOrientation 3) K.carrier (node i) (leaf i) (twist i))
    (hU : Pairwise fun i j => Disjoint (U i) (U j))
    (hn : ∀ i, node i '' nodeDomain ⊆ U i ∧ ∀ k, leaf i k '' leafDomain ⊆ U i)
    (hK : ∀ i t, K 0 t ∉ U i)
    (hT : IsFramedTubes (Manifold.sphereOrientation 3) (stateTubes node leaf S))
    {n : ℕ} (e : Fin n ≃ Fin m × Fin 3 × Bool)
    (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1))
    (hL0 : ∀ t, L 0 t = K 0 t) (hL : ∀ i t, L i.succ t = stateTubes node leaf S (e i) (t, 0)) :
    ∃ L' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1),
      (∀ t, L' 0 t = K 0 t) ∧
        (∀ i t, L' i.succ t = blendedCore c 1 node leaf S (e i) t) ∧ L.IsotopicB L' := by
  have hu : ∀ v, smoothTransition v ∈ Icc (0 : ℝ) 1 := fun v =>
    ⟨smoothTransition.nonneg v, smoothTransition.le_one v⟩
  have hoff : ∀ v x s t, K 0 s ≠ blendedCore c (smoothTransition v) node leaf S x t :=
    fun v x s t h => hK x.1 s (h ▸ blendedCore_mem hc (hu v) hn x t)
  have hsm : ∀ v x, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞
      fun t : ℝ => blendedCore c (smoothTransition v) node leaf S x t := fun v x =>
    ContMDiff.comp (g := fun p : ℝ × ℝ => blendedCore c (smoothTransition p.1) node leaf S x p.2)
      (f := fun t : ℝ => (v, t)) (contMDiff_blendedCore hc hF hT x)
      (contMDiff_const.prodMk contMDiff_id)
  let Φ : ℝ → Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1) := fun v =>
    { toFun := Fin.cases (K 0) fun i => blendedCore c (smoothTransition v) node leaf S (e i)
      contMDiff' := fun a => by
        cases a using Fin.cases with
        | zero => exact K.contMDiff 0
        | succ i => exact hsm v (e i)
      periodic' := fun a => by
        cases a using Fin.cases with
        | zero => exact K.periodic 0
        | succ i => exact periodic_blendedCore hT (e i)
      mfderiv_ne_zero' := fun a t => by
        cases a using Fin.cases with
        | zero => exact K.mfderiv_ne_zero 0 t
        | succ i => exact mfderiv_blendedCore_ne_zero hc (hu v) hF e L hL (e i) t
      injective' := fun a b s t h => by
        cases a using Fin.cases with
        | zero =>
          cases b using Fin.cases with
          | zero => exact ⟨rfl, (K.injective h).2⟩
          | succ j => exact absurd h (hoff v (e j) s t)
        | succ i =>
          cases b using Fin.cases with
          | zero => exact absurd h.symm (hoff v (e i) t s)
          | succ j =>
            obtain ⟨h1, h2⟩ := eq_of_blendedCore_eq hc (hu v) hF hU hn hT h
            exact ⟨congrArg Fin.succ (e.injective h1), h2⟩ }
  have h0 : Φ 0 = L := Knot.Link.ext fun a t => by
    cases a using Fin.cases with
    | zero => exact (hL0 t).symm
    | succ i =>
      show blendedCore c (smoothTransition 0) node leaf S (e i) t = L i.succ t
      rw [hL, smoothTransition.zero, blendedCore_zero]
  refine ⟨Φ 1, fun t => rfl, fun i t => ?_, Φ, fun a => ?_, h0, rfl⟩
  · show blendedCore c (smoothTransition 1) node leaf S (e i) t = _
    rw [smoothTransition.one]
  · cases a using Fin.cases with
    | zero => exact (K.contMDiff 0).comp contMDiff_snd
    | succ i => exact contMDiff_blendedCore hc hF hT (e i)

end SkeinStructure.NullType

end
