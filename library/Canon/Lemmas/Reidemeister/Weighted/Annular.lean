/-
Annularly isotopic links have weighted codes joined by weighted moves among reductions.
-/
import Canon.Lemmas.Knot.AnnularIsotopy
import Canon.Lemmas.Reidemeister.Inscribed
import Canon.Lemmas.Reidemeister.InscribedLink
import Canon.Lemmas.Reidemeister.IsotopySlides
import Canon.Lemmas.Reidemeister.LabelledSlides
import Canon.Lemmas.Reidemeister.PatternMoves
import Canon.Lemmas.Reidemeister.Weighted.AnnularRotation
import Canon.Lemmas.Reidemeister.Weighted.MarkedChain
import Canon.Lemmas.Reidemeister.Weighted.RayLoop
import Canon.Lemmas.Reidemeister.Weighted.RayCode
import Canon.Lemmas.Reidemeister.Weighted.RayLoopExists
import Canon.Lemmas.Reidemeister.Weighted.RayRegion

/-!
# The weighted codes of annularly isotopic links

The weighted code of a link in the thickened annulus, whose weights are the alternating sums of
the meetings with a ray, changes along an annular isotopy only by weighted moves between
reductions of marked codes.  The link is enlarged by a strand along the ray and two markers, all
three at rest, inscribed polygons follow the isotopy, and their moves reduce to weighted moves.

## Main result

* `Reidemeister.reducedChain_hitCode`.
-/

open Set Filter Topology
open scoped Manifold ContDiff
open Diagram (vertProj)

namespace Reidemeister

/-- The labelled codes of read-off data with the same crossings, signs, successors and curves of
the passages are equal. -/
theorem GaussReadOff.labelledCode_congr {κ : Type*} {T T' : κ → ℝ}
    {γ γ' : κ → ℝ → EuclideanSpace ℝ (Fin 3)} {n : ℕ} {pt pt' : Fin n → Bool → κ × ℝ}
    {sgn : Fin n → Bool} {nxt : Fin n × Bool → Fin n × Bool} {loops : ℕ}
    (h : GaussReadOff T γ pt sgn nxt loops) (h' : GaussReadOff T' γ' pt' sgn nxt loops)
    [h.toGaussCode.Planar] [h'.toGaussCode.Planar] (hpt : ∀ c b, (pt' c b).1 = (pt c b).1) :
    h'.labelledCode = h.labelledCode := by
  have e : (fun q : Fin n × Bool => (pt' q.1 q.2).1) = fun q => (pt q.1 q.2).1 :=
    funext fun q => hpt q.1 q.2
  unfold GaussReadOff.labelledCode
  congr 1

variable {k : ℕ}

/-- A renumbering of the components: the same Gauss data, meetings and weighted code. -/
theorem exists_reindexed {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k}
    {P : Diagram.PlaneDiagram k} (hP : P.IsProjectionOf K) (σ : Equiv.Perm (Fin k)) {N : ℕ}
    {α : ℝ} {x : Fin N → Fin k × ℝ} (hx : IsRayHits P α x) {n : ℕ}
    {pt : Fin n → Bool → Fin k × ℝ} {sgn : Fin n → Bool} {nxt : Fin n × Bool → Fin n × Bool}
    {loops : ℕ}
    (h : GaussReadOff (fun _ : Fin k => 2 * Real.pi) (fun i => K i) pt sgn nxt loops)
    [h.toGaussCode.Planar] :
    (P.reindex σ).IsProjectionOf (K.reindex σ) ∧
      IsRayHits (P.reindex σ) α (fun m => (σ.symm (x m).1, (x m).2)) ∧
      ∃ (h' : GaussReadOff (fun _ : Fin k => 2 * Real.pi) (fun i => K.reindex σ i)
          (fun c b => (σ.symm (pt c b).1, (pt c b).2)) sgn nxt loops) (_ : h'.toGaussCode.Planar),
        h'.hitCode (fun m => (σ.symm (x m).1, (x m).2)) = h.hitCode x := by
  have hsame : ∀ y z : Fin k × ℝ, SamePoint (fun _ : Fin k => 2 * Real.pi)
      (σ.symm y.1, y.2) (σ.symm z.1, z.2) ↔ SamePoint (fun _ => 2 * Real.pi) y z := fun y z => by
    simp [SamePoint]
  refine ⟨⟨fun i t => hP.1 (σ i) t, fun i j s t he hne => ?_⟩,
    ⟨fun m m' hm => ?_, fun m => ?_, fun i t hit => ?_, fun m => ?_⟩, ?_⟩
  · exact hP.2 (σ i) (σ j) s t he fun ⟨e, r⟩ => hne ⟨σ.injective e, r⟩
  · simpa [Diagram.PlaneDiagram.reindex] using hx.strictMono hm
  · simpa [Diagram.PlaneDiagram.reindex] using hx.onRay m
  · obtain ⟨m, e, r⟩ := hx.exhaust (σ i) t hit
    exact ⟨m, by simp [← e], r⟩
  · simpa [Diagram.PlaneDiagram.reindex] using hx.transversal m
  have hKσ : ∀ a, (K.reindex σ).toFun (σ.symm a) = K.toFun a := fun a => by
    funext t
    simp
  have h' : GaussReadOff (fun _ : Fin k => 2 * Real.pi) (fun i => K.reindex σ i)
      (fun c b => (σ.symm (pt c b).1, (pt c b).2)) sgn nxt loops := by
    refine ⟨fun c => ?_, fun c => ?_, fun c b c' b' hs => h.inj c b c' b' ((hsame _ _).1 hs),
      fun y z hyz hne => ?_, fun c => ?_, fun c => ?_, fun q => ?_, ?_⟩
    · simpa [SameShadowAt] using h.shadow c
    · simpa using h.height c
    · obtain ⟨c, b, h1, h2⟩ := h.complete (σ y.1, y.2) (σ z.1, z.2)
        (by simpa [SameShadowAt] using hyz) (fun hs => hne (by
          simpa using (hsame (σ y.1, y.2) (σ z.1, z.2)).2 hs))
      exact ⟨c, b, by simpa using (hsame _ _).2 h1, by simpa using (hsame _ _).2 h2⟩
    · simpa [turn, hKσ] using h.turn_ne c
    · simpa [turn, hKσ] using h.sgn_iff c
    · obtain ⟨h1, l, h2, h3, h4⟩ := h.next q
      exact ⟨congrArg σ.symm h1, l, h2, h3, fun c j hc => h4 c j (σ.symm.injective hc)⟩
    · rw [h.loops_eq]
      refine Nat.card_congr (σ.symm.subtypeEquiv fun i => ?_)
      simp
  have hG : h'.toGaussCode.Planar := ‹h.toGaussCode.Planar›
  refine ⟨h', hG, ?_⟩
  unfold GaussReadOff.hitCode
  congr 1
  · funext q
    classical
    unfold arcHitWeight
    refine Finset.sum_congr rfl fun i _ => if_congr ?_ rfl rfl
    simp [ArcContains]
  · classical
    have hset : ({i | ∀ q : Fin n × Bool, (σ.symm (pt q.1 q.2).1) ≠ i} : Finset (Fin k)) =
        ({i | ∀ q : Fin n × Bool, (pt q.1 q.2).1 ≠ i} : Finset (Fin k)).map σ.symm.toEmbedding := by
      ext i
      simp [Equiv.symm_apply_eq]
    unfold loopHitWeights
    convert congrArg (fun s : Finset (Fin k) => s.val.map (circleHitWeight fun m =>
      (σ.symm (x m).1, (x m).2))) hset using 1
    · congr 2
      ext i
      simp
    · rw [Finset.map_val, Multiset.map_map]
      congr 1
      · funext i
        unfold circleHitWeight
        refine Finset.sum_congr rfl fun m _ => ?_
        simp
      · congr 1
        ext i
        simp

/-- In a smooth periodic family of curves that lie in given open sets, the edges of inscribed
polygons with many vertices lie in these sets. -/
theorem exists_edgesIn_inscribed {ι : Type*} [Finite ι] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {G : ι → ℝ → ℝ → E}
    (hG : ∀ i, Continuous fun p : ℝ × ℝ => G i p.1 p.2)
    (hper : ∀ i u, Function.Periodic (G i u) (2 * Real.pi)) {Ω : ι → Set E}
    (hΩ : ∀ i, IsOpen (Ω i)) (hmem : ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, G i u t ∈ Ω i) :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m → ∀ a, ∀ u ∈ Icc (0 : ℝ) 1,
      EdgesIn (cyclicNext ι m) (fun p => Ω p.1) (inscribed m a fun i => G i u) := by
  have key : ∀ i, ∃ η > 0, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, ∀ h ∈ Ioo (0 : ℝ) η, ∀ s ∈ Icc (0 : ℝ) 1,
      (1 - s) • G i u t + s • G i u (t + h) ∈ Ω i := by
    intro i
    have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi + 1)) :=
      isCompact_Icc.prod isCompact_Icc
    obtain ⟨δ, hδ, hsub⟩ := (hK.image (hG i)).exists_thickening_subset_open (hΩ i) (by
      rintro _ ⟨⟨u, t⟩, ⟨hu, -⟩, rfl⟩
      exact hmem i u hu t)
    obtain ⟨η, hη, hmod⟩ := Metric.uniformContinuousOn_iff.1
      (hK.uniformContinuousOn_of_continuous (hG i).continuousOn) δ hδ
    refine ⟨min η 1, lt_min hη one_pos, fun u hu t h hh s hs => ?_⟩
    set t' := t - toIcoDiv Real.two_pi_pos 0 t • (2 * Real.pi) with ht'def
    have ht' : t' ∈ Ico 0 (2 * Real.pi) := by
      rw [ht'def, self_sub_toIcoDiv_zsmul]
      simpa using toIcoMod_mem_Ico' Real.two_pi_pos t
    have he : G i u t = G i u t' := ((hper i u).sub_zsmul_eq _).symm
    obtain ⟨t'', ht'', he'⟩ : ∃ t'', t'' = t' + h ∧ G i u t'' = G i u (t + h) := by
      refine ⟨_, rfl, ?_⟩
      rw [ht'def, show ∀ c : ℝ, t - c + h = t + h - c from fun c => by ring]
      exact (hper i u).sub_zsmul_eq _
    have hm1 : (u, t') ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi + 1) :=
      ⟨hu, ht'.1, by linarith [ht'.2]⟩
    have hm2 : (u, t'') ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi + 1) :=
      ⟨hu, by linarith [ht'.1, hh.1], by linarith [ht'.2, hh.2.trans_le (min_le_right η 1)]⟩
    have hd := hmod _ hm2 _ hm1 (by
      simp [Prod.dist_eq, ht'', abs_of_pos hh.1]
      exact ⟨hη, hh.2.trans_le (min_le_left η 1)⟩)
    rw [he, ← he']
    refine hsub (Metric.mem_thickening_iff.2 ⟨_, mem_image_of_mem _ hm1, ?_⟩)
    rw [dist_eq_norm] at hd ⊢
    have : (1 - s) • G i u t' + s • G i u t'' - G i u t' = s • (G i u t'' - G i u t') := by
      rw [sub_smul, one_smul, smul_sub]
      abel
    rw [this, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hs.2) hd
  choose η hη hkey using key
  obtain ⟨η₀, hη₀, hle⟩ : ∃ η₀ > 0, ∀ i, η₀ ≤ η i := by
    rcases isEmpty_or_nonempty ι with hι | hι
    · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
    · obtain ⟨i₀, hi₀⟩ := Finite.exists_min η
      exact ⟨η i₀, hη i₀, hi₀⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * Real.pi / η₀)
  refine ⟨max N 1, fun m hm a u hu p s hs => ?_⟩
  have : NeZero m := ⟨by omega⟩
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 (NeZero.pos m)
  have hh : 2 * Real.pi / m ∈ Ioo (0 : ℝ) (η p.1) := by
    refine ⟨by positivity, lt_of_lt_of_le ?_ (hle p.1)⟩
    rw [div_lt_iff₀ hm0]
    have h1 : (N : ℝ) ≤ m := Nat.cast_le.2 (le_trans (le_max_left N 1) hm)
    rw [div_lt_iff₀ hη₀] at hN
    nlinarith
  have h1 := hkey p.1 u hu (a + (p.2.val : ℤ) * (2 * Real.pi / m)) _ hh s hs
  have e0 : (((p.2.val : ℕ) : ℤ) : ZMod m) = p.2 := by simp
  have e1 := inscribed_intCast (m := m) (fun i => hper i u) a p.1 (p.2.val : ℤ)
  have e2 := inscribed_intCast (m := m) (fun i => hper i u) a p.1 ((p.2.val : ℤ) + 1)
  rw [Int.cast_add, Int.cast_one, e0] at e2
  rw [e0] at e1
  have e3 : a + ((p.2.val : ℤ) : ℝ) * (2 * Real.pi / m) + 2 * Real.pi / m =
      a + (((p.2.val : ℤ) : ℝ) + 1) * (2 * Real.pi / m) := by ring
  rw [e3] at h1
  rw [edgePoint, cyclicNext, e1]
  convert h1 using 3
  rw [e2]
  push_cast
  rfl


/-- The regions of the link, the strand and the markers are open. -/
theorem isOpen_rayRegion (j : Fin k ⊕ Fin 3) : IsOpen (rayRegion k j) := by
  have hn : Continuous fun p : EuclideanSpace ℝ (Fin 3) => ‖vertProj p‖ := by
    unfold Diagram.vertProj
    fun_prop
  have hz : Continuous fun p : EuclideanSpace ℝ (Fin 3) => p 2 := by fun_prop
  rcases j with i | j
  · exact (isOpen_lt continuous_const hn).inter ((isOpen_lt hn continuous_const).inter
      (isOpen_lt continuous_const hz))
  · obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    · exact isOpen_lt hz continuous_const
    · exact (isOpen_lt hn continuous_const).inter ((isOpen_lt continuous_const hz).inter
        (isOpen_lt hz continuous_const))
    · exact (isOpen_lt continuous_const hn).inter ((isOpen_lt continuous_const hz).inter
        (isOpen_lt hz continuous_const))

/-- A link moving in the thickened annulus and auxiliary curves at rest form a curve family. -/
theorem isCurveFamily_rayLoop {P : Diagram.PlaneDiagram k} {α tV tW : ℝ}
    {S : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 3)} (hS : IsRayLoop P α S tV tW)
    (F : ℝ → Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k)
    (hF : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ fun p : ℝ × ℝ => F p.1 i p.2)
    (hA : ∀ u, (F u).IsAnnular) :
    IsCurveFamily (fun j u t => Sum.elim (fun i => F u i) S j t)
      (fun j u t => deriv (Sum.elim (fun i => F u i) S j) t) := by
  refine isCurveFamily_of_contDiff (g := fun j p => Sum.elim (fun i => F p.1 i) S j p.2)
    (fun j => ?_) (fun j u => ?_) (fun j u _ t => ?_) (fun u _ a b s t h => ?_)
  · rcases j with i | j
    · exact (Knot.Link.contMDiff_prod_iff_contDiff.1 (hF i)).of_le (by simp)
    · exact (((hS.contDiff j).comp contDiff_snd).of_le (by simp))
  · rcases j with i | j
    · exact (F u).periodic i
    · exact hS.periodic j
  · rcases j with i | j
    · exact (F u).deriv_ne_zero i t
    · exact hS.deriv_ne_zero j t
  · rcases a with a | a <;> rcases b with b | b <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
    · obtain ⟨rfl, r⟩ := (F u).injective h
      exact ⟨rfl, r⟩
    · exfalso
      obtain ⟨-, hz, -⟩ := hA u a s
      have hb := hS.mem b t
      rw [← h] at hb
      obtain rfl | rfl | rfl : b = 0 ∨ b = 1 ∨ b = 2 := by omega
      all_goals
        simp [rayRegion] at hb
        linarith
    · exfalso
      obtain ⟨-, hz, -⟩ := hA u b t
      have ha := hS.mem a s
      rw [h] at ha
      obtain rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 := by omega
      all_goals
        simp [rayRegion] at ha
        linarith
    · obtain rfl : a = b := eq_of_mem_rayRegion (hS.mem a s) (by rw [h]; exact hS.mem b t)
      obtain ⟨-, j, hj⟩ := hS.simple a s t (congrArg vertProj h)
      exact ⟨rfl, -j, by push_cast; linarith⟩

/-- **The weighted codes of two annularly isotopic links.**  For projections of two annularly
isotopic links with rays that meet them transversally and Gauss data read off the links, the two
codes with the alternating sums of the meetings as weights are joined by weighted moves between
reductions of marked codes. -/
theorem reducedChain_hitCode
    {K K' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k} (hiso : K.AnnularIsotopic K')
    {P P' : Diagram.PlaneDiagram k} (hP : P.IsProjectionOf K) (hP' : P'.IsProjectionOf K')
    {N N' : ℕ} {α α' : ℝ} {x : Fin N → Fin k × ℝ} {x' : Fin N' → Fin k × ℝ}
    (hx : IsRayHits P α x) (hx' : IsRayHits P' α' x') {n n' : ℕ}
    {pt : Fin n → Bool → Fin k × ℝ} {sgn : Fin n → Bool} {nxt : Fin n × Bool → Fin n × Bool}
    {loops : ℕ} {pt' : Fin n' → Bool → Fin k × ℝ} {sgn' : Fin n' → Bool}
    {nxt' : Fin n' × Bool → Fin n' × Bool} {loops' : ℕ}
    (h : GaussReadOff (fun _ : Fin k => 2 * Real.pi) (fun i => K i) pt sgn nxt loops)
    [h.toGaussCode.Planar]
    (h' : GaussReadOff (fun _ : Fin k => 2 * Real.pi) (fun i => K' i) pt' sgn' nxt' loops')
    [h'.toGaussCode.Planar] :
    (rayMarkers k).ReducedChain (h.hitCode x) (h'.hitCode x') := by
  -- the two rays get one direction
  have hA' : K'.IsAnnular := by
    obtain ⟨σ, F, -, -, h1, hA⟩ := hiso
    exact h1 ▸ hA 1
  obtain ⟨K₁, P₁, hK₁, hP₁, hread₁, hhits⟩ := exists_rotated hA' hP' (α - α')
  have hx₁ : IsRayHits P₁ α x' := by simpa using hhits hx'
  have h₁ := hread₁ h'
  have : h₁.toGaussCode.Planar := ‹h'.toGaussCode.Planar›
  change (rayMarkers k).ReducedChain (h.hitCode x) (h₁.hitCode x')
  obtain ⟨σ, F, hF, hF0, hF1, hFA⟩ := hiso.trans hK₁
  -- the components are numbered alike
  obtain ⟨hPσ, hxσ, hσ, hσG, hcode⟩ := exists_reindexed hP σ hx h
  rw [← hcode]
  have hK0 : (K.reindex σ).IsAnnular := hF0 ▸ hFA 0
  have hK1 : K₁.IsAnnular := hF1 ▸ hFA 1
  obtain ⟨S, tV, tW, hS, hS₁⟩ := exists_isRayLoop (P.reindex σ) P₁
    (fun i t => hPσ.1 i t ▸ (IsRayLoop.norm_vertProj_mem hK0 i t).1)
    (fun i t => hP₁.1 i t ▸ (IsRayLoop.norm_vertProj_mem hK1 i t).1) hxσ hx₁
  obtain ⟨c, q, sgq, nq, lq, hq⟩ := hS.exists_gaussReadOff hPσ hK0
  obtain ⟨c₁, q₁, sgq₁, nq₁, lq₁, hq₁⟩ := hS₁.exists_gaussReadOff hP₁ hK1
  -- polygons inscribed with one offset
  have hgen : ∀ {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k} {P : Diagram.PlaneDiagram k},
      P.IsProjectionOf K → IsRayLoop P α S tV tW →
        IsGeneric (2 * Real.pi) fun j t => vertProj (Sum.elim (fun i => K i) S j t) := by
    intro K P hP hS
    convert hS.generic using 1
    funext j t
    rcases j with i | j
    · exact (hP.1 i t).symm
    · rfl
  have hsmooth : ∀ (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k) (j : Fin k ⊕ Fin 3),
      ContDiff ℝ 1 (Sum.elim (fun i => K i) S j) := by
    rintro K (i | j)
    · exact (K.contDiff i).of_le (by simp)
    · exact (hS.contDiff j).of_le (by simp)
  have hperiodic : ∀ (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k) (j : Fin k ⊕ Fin 3),
      Function.Periodic (Sum.elim (fun i => K i) S j) (2 * Real.pi) := by
    rintro K (i | j)
    · exact K.periodic i
    · exact hS.periodic j
  classical
  let T : Finset ℝ := (Finset.univ.image fun z : Fin c × Bool => (q z.1 z.2).2) ∪
    Finset.univ.image fun z : Fin c₁ × Bool => (q₁ z.1 z.2).2
  have hθ : (0 : ℝ) < 1 / (2 * (2 * T.card + 1)) := by positivity
  obtain ⟨N₁, hN₁⟩ := hq.exists_interp (hsmooth _) (hperiodic _) (hgen hPσ hS) hθ
  obtain ⟨N₂, hN₂⟩ := hq₁.exists_interp (hsmooth _) (hperiodic _) (hgen hP₁ hS₁) hθ
  have hG := isCurveFamily_rayLoop hS F hF hFA
  obtain ⟨N₃, κ₀, hκ₀, hN₃⟩ := hG.exists_isEmbedded_of_close
  obtain ⟨N₄, hN₄⟩ := exists_edgesIn_inscribed
    (G := fun j u t => Sum.elim (fun i => F u i) S j t) (fun j => hG.continuous j)
    (fun j u => hperiodic (F u) j) (Ω := rayRegion k) isOpen_rayRegion
    (fun j u _ t => hS.mem_rayRegion (hFA u) (j, t))
  set m := max (max N₁ N₂) (max (max N₃ N₄) 4) with hm
  have : NeZero m := ⟨by omega⟩
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 (NeZero.pos m)
  have hη : (0 : ℝ) < 2 * Real.pi / m := by positivity
  obtain ⟨a, δ, hδ, hoff⟩ := exists_offset T hη
  have hgrid : ∀ z ∈ T, ∀ j : ℤ,
      1 / (2 * (2 * T.card + 1)) * (2 * Real.pi / m) ≤ |z - a - j * (2 * Real.pi / m)| :=
    fun z hz j => by
      have := hoff a (by simpa using hδ.le) z hz j
      rwa [one_div_mul_eq_div]
  have e1 : 2 * Real.pi / (2 * Real.pi / m) = m := by field_simp
  have hpoly : ∀ {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k} {c : ℕ}
      {q : Fin c → Bool → (Fin k ⊕ Fin 3) × ℝ} {sg : Fin c → Bool}
      {nq : Fin c × Bool → Fin c × Bool} {lq : ℕ},
      (∃ pt' : Fin c → Bool → (Fin k ⊕ Fin 3) × ℝ,
        GaussReadOff (fun _ => 2 * Real.pi)
          (fun j => interp (2 * Real.pi / m) a (Sum.elim (fun i => K i) S j)) pt' sg nq lq ∧
        (∀ c b, (pt' c b).1 = (q c b).1) ∧
        (∀ c b, |(pt' c b).2 - (q c b).2| ≤ 1 / (2 * (2 * T.card + 1)) / 2 * (2 * Real.pi / m)) ∧
        (∀ c b (j : ℤ), (pt' c b).2 ≠ a + j * (2 * Real.pi / m))) →
      ∃ pt' : Fin c → Bool → (Fin k ⊕ Fin 3) × ℝ,
        GaussReadOff (fun _ => (m : ℝ))
          (polyCurve (inscribed m a (Sum.elim (fun i => K i) S))) pt' sg nq lq ∧
        (∀ c b, (pt' c b).1 = (q c b).1) ∧
        Regular (cyclicNext _ m) (inscribed m a (Sum.elim (fun i => K i) S)) := by
    rintro K c q sg nq lq ⟨pt', hpt', hlab, -, hne⟩
    have h1 := hpt'.comp_add_mul a hη
    have e2 : (fun (j : Fin k ⊕ Fin 3) (y : ℝ) =>
        interp (2 * Real.pi / m) a (Sum.elim (fun i => K i) S j) (a + y * (2 * Real.pi / m))) =
        polyCurve (inscribed m a (Sum.elim (fun i => K i) S)) := by
      funext j y
      exact (polyCurve_inscribed (hperiodic K) a j y).symm
    rw [e1, e2] at h1
    refine ⟨_, h1, hlab, h1.regular fun c b J hJ => hne c b J ?_⟩
    have hJ' : ((pt' c b).2 - a) / (2 * Real.pi / m) = J := hJ
    rw [div_eq_iff hη.ne'] at hJ'
    linarith
  obtain ⟨r, hr, hrl, hreg⟩ := hpoly (hN₁ m (by omega) a fun z b j =>
    hgrid _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ (z, b)))) j)
  obtain ⟨r₁, hr₁, hrl₁, hreg₁⟩ := hpoly (hN₂ m (by omega) a fun z b j =>
    hgrid _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (z, b)))) j)
  have hrP := hr.planar_of_regular hreg
  have hrP₁ := hr₁.planar_of_regular hreg₁
  have hqP : hq.toGaussCode.Planar := hrP
  have hqP₁ : hq₁.toGaussCode.Planar := hrP₁
  obtain ⟨hM, hR⟩ := hS.marks_and_reduced hPσ hK0 hxσ hσ hq
  obtain ⟨hM₁, hR₁⟩ := hS₁.marks_and_reduced hP₁ hK1 hx₁ h₁ hq₁
  rw [← hq.labelledCode_congr hr hrl] at hM hR
  rw [← hq₁.labelledCode_congr hr₁ hrl₁] at hM₁ hR₁
  -- the path of polygons
  obtain ⟨W, hW, hW₀, hWm⟩ := exists_isOpen_marks hreg hr.isEmbedded hr hM
  let γ : ℝ → (Fin k ⊕ Fin 3) × ZMod m → EuclideanSpace ℝ (Fin 3) := fun u =>
    inscribed m a fun j => Sum.elim (fun i => F u i) S j
  have hγ0 : γ 0 = inscribed m a (Sum.elim (fun i => K.reindex σ i) S) := by simp only [γ, hF0]
  have hγ1 : γ 1 = inscribed m a (Sum.elim (fun i => K₁ i) S) := by simp only [γ, hF1]
  let U : Set ((Fin k ⊕ Fin 3) × ZMod m → EuclideanSpace ℝ (Fin 3)) :=
    {v | EdgesIn (cyclicNext _ m) (fun p => rayRegion k p.1) v} ∩
      (fun v p => v (.inr p.1, p.2)) ⁻¹' W
  have hU : IsOpen U := (isOpen_setOf_edgesIn _
    fun p : (Fin k ⊕ Fin 3) × ZMod m => isOpen_rayRegion p.1).inter
    (hW.preimage (continuous_pi fun p : Fin 3 × ZMod m =>
      continuous_apply ((.inr p.1, p.2) : (Fin k ⊕ Fin 3) × ZMod m)))
  have hcont : Continuous γ := by
    have := hG.continuous_inscribed m a a
    simpa [γ, ← two_mul, sub_mul, add_comm] using this
  have hin : ∀ u ∈ Icc (0 : ℝ) 1, IsEmbedded (cyclicNext _ m) (γ u) ∧ γ u ∈ U := by
    refine fun u hu => ⟨hN₃ m (by omega) u hu a _ fun p => ?_, hN₄ m (by omega) a u hu, hW₀⟩
    simp only [γ, sub_self, norm_zero]
    positivity
  have hr' : GaussReadOff (fun _ => (m : ℝ)) (polyCurve (γ 0)) r sgq nq lq := hγ0 ▸ hr
  have hr₁' : GaussReadOff (fun _ => (m : ℝ)) (polyCurve (γ 1)) r₁ sgq₁ nq₁ lq₁ := hγ1 ▸ hr₁
  have : hr'.toGaussCode.Planar := hrP
  have : hr₁'.toGaussCode.Planar := hrP₁
  have hchain := labelledChain_of_path (m := m) (by omega) hU ((rayMarkers k).keptByTriangle)
    (fun v hv hvreg _ => fun _ _ _ _ _ hread _ => hWm v hv.1 hv.2 hvreg hread inferInstance)
    hcont.continuousOn hin (hγ0 ▸ hreg) (hγ1 ▸ hreg₁) hr' hr₁'
  exact (Markers.joined_of_labelledChain hchain hM
    (hWm _ (hγ0 ▸ (hin 0 (left_mem_Icc.2 zero_le_one)).2.1) hW₀ hreg hr hrP).2).2 _ _ hR hR₁

end Reidemeister
