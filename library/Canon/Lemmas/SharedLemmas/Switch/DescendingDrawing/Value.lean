import Canon.Lemmas.SharedLemmas.Switch.DescendingDrawing.Height
import Canon.Lemmas.Analysis.PointPush
import Canon.Lemmas.GaussDiagram.Goussarov.FingerMove
import Canon.Lemmas.GaussDiagram.Goussarov.Renaming
import Canon.Lemmas.GaussDiagram.Goussarov.Skein
import Mathlib.Data.Fin.Tuple.Sort

/-!
# The values on descending drawings

In a descending drawing no arrow has a point on the interval before the first point of a chord, and
at every crossing the branch met first is above.  After a change of parameter two descending
drawings with the same chord diagram have their chords at the same parameters, so their lifts
resolve descending diagrams with the same chords and signs.  Hence they are isotopic, and an
invariant of long knots has the same value on both drawings.

## Main results

* `SharedLemmas.DescendingDrawing.value_eq`: descending drawings with one chord diagram have one
  value.
-/

open Set Filter Descending Knot GaussWord GaussWord.Drawing
open scoped ContDiff Topology

noncomputable section

namespace SharedLemmas.DescendingDrawing

variable {k : ℕ} {d d' : Drawing} {θ : ℝ → ℝ} {τ : ChordTimes k} {a : Fin k → ℕ} {s : Fin k → ℤˣ}

/-- A change of parameter of the line: smooth and increasing, and the identity far out. -/
structure IsChange (θ : ℝ → ℝ) : Prop where
  /-- The change is smooth. -/
  contDiff : ContDiff ℝ ∞ θ
  /-- The change is increasing. -/
  deriv_pos : ∀ t, 0 < deriv θ t
  /-- The change is the identity far out. -/
  eq_self : ∃ R, ∀ t, R ≤ |t| → θ t = t

/-- A long knot in a new parameter is an isotopic long knot. -/
theorem exists_comp (K : LongKnot) (hθ : IsChange θ) :
    ∃ L : LongKnot, (∀ t, L t = K (θ t)) ∧ K.Isotopic L := by
  set σ : ℝ → ℝ := Real.smoothTransition with hσ
  let φ : ℝ → ℝ → ℝ := fun u t => (1 - σ u) * t + σ u * θ t
  have hφ : ContDiff ℝ ∞ fun x : ℝ × ℝ => φ x.1 x.2 :=
    ((contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst)).mul contDiff_snd).add
      ((Real.smoothTransition.contDiff.comp contDiff_fst).mul (hθ.contDiff.comp contDiff_snd))
  have hφs : ∀ u, ContDiff ℝ ∞ (φ u) := fun u => hφ.comp (contDiff_const.prodMk contDiff_id)
  have hφd : ∀ u t, 0 < deriv (φ u) t := fun u t => by
    have hd : HasDerivAt (φ u) ((1 - σ u) * 1 + σ u * deriv θ t) t :=
      ((hasDerivAt_id t).const_mul _).add
        ((hθ.contDiff.differentiable (by simp) t).hasDerivAt.const_mul _)
    rw [hd.deriv]
    rcases (Real.smoothTransition.nonneg u).eq_or_lt with h0 | h0
    · simp [hσ, ← h0]
    · nlinarith [mul_pos h0 (hθ.deriv_pos t), Real.smoothTransition.le_one u]
  obtain ⟨R, hR⟩ := hθ.eq_self
  obtain ⟨R', hR'⟩ := K.eq_line'
  have hline : ∀ u t, max R R' ≤ |t| → K (φ u t) = LongKnot.line t := fun u t ht => by
    rw [show φ u t = t by simp only [φ, hR t (le_of_max_le_left ht)]; ring]
    exact hR' t (le_of_max_le_right ht)
  let F : ℝ → LongKnot := fun u =>
    { toFun := fun t => K (φ u t)
      contDiff' := K.contDiff'.comp (hφs u)
      deriv_ne_zero' := fun t => by
        have hd := (K.contDiff'.differentiable (by simp) _).hasDerivAt.scomp t
          ((hφs u).differentiable (by simp) t).hasDerivAt
        exact ne_of_eq_of_ne hd.deriv (smul_ne_zero (hφd u t).ne' (K.deriv_ne_zero' _))
      injective' := K.injective'.comp (strictMono_of_deriv_pos (hφd u)).injective
      eq_line' := ⟨_, hline u⟩ }
  refine ⟨F 1, fun t => by simp [F, φ, hσ], F, K.contDiff'.comp hφ, ⟨_, hline⟩, ?_, rfl⟩
  exact LongKnot.ext fun t => by simp [F, φ, hσ, Real.smoothTransition.zero_of_nonpos le_rfl]

/-- The chords of a drawing in the parameter `θ`, numbered by their first parameters: the
parameters `τ`, the names `a` and the signs `s`. -/
structure IsChordData (d : Drawing) (θ : ℝ → ℝ) (τ : ChordTimes k) (a : Fin k → ℕ)
    (s : Fin k → ℤˣ) : Prop where
  /-- The first point of a chord. -/
  mem_left : ∀ i, (θ (τ.L i), ⟨a i, none, s i⟩) ∈ d.pts
  /-- The second point of a chord. -/
  mem_right : ∀ i, (θ (τ.R i), ⟨a i, none, s i⟩) ∈ d.pts
  /-- All chords are numbered. -/
  subset_image : chd d.word ⊆ Finset.univ.image a

/-- Every drawing has such a numbering. -/
theorem exists_isChordData (d : Drawing) :
    ∃ (k : ℕ) (τ : ChordTimes k) (a : Fin k → ℕ) (s : Fin k → ℤˣ), IsChordData d id τ a s := by
  classical
  have hfirst : ∀ c : chd d.word, ∃ p ∈ d.pts, ∃ q ∈ d.pts,
      p.2.name = (c : ℕ) ∧ q.2.name = (c : ℕ) ∧ p.1 < q.1 := fun c =>
    exists_first (by rw [names_eq_arr_union_chd]; exact Finset.mem_union_right _ c.2)
  choose p hp q hq hpa hqa hlt using hfirst
  let e₀ : Fin (chd d.word).card ≃ chd d.word := (chd d.word).equivFin.symm
  let e : Fin (chd d.word).card ≃ chd d.word := (Tuple.sort fun j => (p (e₀ j)).1).trans e₀
  have hchord : ∀ c, (p c).2 = ⟨c, none, (p c).2.sign⟩ ∧ (q c).2 = ⟨c, none, (p c).2.sign⟩ := by
    intro c
    obtain ⟨x, hx, hxk, hxa⟩ := mem_chd.1 c.2
    have hk : ∀ r ∈ d.pts, r.2.name = (c : ℕ) → r.2 = ⟨c, none, x.sign⟩ := fun r hr h => by
      have h1 := (d.isValid.kind_none_iff hx (List.mem_map_of_mem hr) (hxa.trans h.symm)).1 hxk
      have h2 := d.isValid.sign_eq hx (List.mem_map_of_mem hr) (hxa.trans h.symm)
      rw [← h, h2, ← h1]
    have h := hk _ (hp c) (hpa c)
    rw [hk _ (hq c) (hqa c), h]
    exact ⟨rfl, rfl⟩
  have hne : ∀ {r r' : ℝ × Pt} {c c' : chd d.word}, r ∈ d.pts → r' ∈ d.pts → r.2.name = (c : ℕ) →
      r'.2.name = (c' : ℕ) → r.1 = r'.1 → r = r' ∧ c = c' := fun hr hr' h h' e => by
    obtain rfl := eq_of_fst_eq hr hr' e
    exact ⟨rfl, Subtype.ext (h.symm.trans h')⟩
  refine ⟨_, ⟨fun i => (p (e i)).1, fun i => (q (e i)).1, fun i => hlt _, ?_, fun i j h => ?_,
    fun i j h => e.injective (hne (hq _) (hq _) (hqa _) (hqa _) h).2⟩, fun i => e i,
    fun i => (p (e i)).2.sign, fun i => ?_, fun i => ?_, fun c hc => ?_⟩
  · exact (Tuple.monotone_sort fun j => (p (e₀ j)).1).strictMono_of_injective fun i j h =>
      e.injective (hne (hp _) (hp _) (hpa _) (hpa _) h).2
  · obtain ⟨h1, h2⟩ := hne (hq _) (hp _) (hqa _) (hpa _) h
    rw [h2] at h1
    exact absurd (congrArg Prod.fst h1) (hlt _).ne'
  · rw [id, ← (hchord (e i)).1]
    exact hp _
  · rw [id, ← (hchord (e i)).2]
    exact hq _
  · exact Finset.mem_image.2 ⟨e.symm ⟨c, hc⟩, Finset.mem_univ _, by simp⟩

/-- If the chord diagrams of two drawings differ by a renaming, then a change of parameter carries
the points of the chords of one to those of the other. -/
theorem exists_isChange {σ : Equiv.Perm ℕ} (h : skel d'.word = (skel d.word).map (rename σ)) :
    ∃ θ, IsChange θ ∧ ∀ p ∈ d.pts, p.2.kind = none → (θ p.1, rename σ p.2) ∈ d'.pts := by
  let c : Drawing → List (ℝ × Pt) := fun d => d.pts.filter fun p => p.2.kind.isNone
  have hc : ∀ d, skel d.word = (c d).map Prod.snd := fun d => by
    simp [c, skel, word, List.filter_map, Function.comp_def]
  have hmono : ∀ d, StrictMono fun i : Fin (c d).length => (c d)[i].1 := fun d i j hij => by
    have hs : (c d).Pairwise fun p q => p.1 < q.1 :=
      (List.pairwise_map.1 d.sorted).sublist List.filter_sublist
    exact List.pairwise_iff_getElem.1 hs i j i.2 j.2 hij
  rw [hc, hc] at h
  have hlen : (c d).length = (c d').length := by simpa using (congrArg List.length h).symm
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ p ∈ c d ++ c d', -M < p.1 ∧ p.1 < M := by
    obtain ⟨M, hM⟩ := ((c d ++ c d').map fun p => |p.1|).toFinset.exists_le
    refine ⟨M + 1, fun p hp => abs_lt.1 ((hM |p.1| ?_).trans_lt (lt_add_one M))⟩
    exact List.mem_toFinset.2 (List.mem_map_of_mem hp)
  obtain ⟨θ, hθ, hθd, ha, hb, hval⟩ := SmoothReparam.exists_contDiff_deriv_pos_apply_eq (hmono d)
    ((hmono d').comp (Fin.cast_strictMono hlen)) (fun i => (hM (c d)[i] (by simp)).1)
    (fun i => (hM (c d)[i] (by simp)).2) (fun i => (hM (c d')[Fin.cast hlen i] (by simp)).1)
    (fun i => (hM (c d')[Fin.cast hlen i] (by simp)).2)
  refine ⟨θ, ⟨hθ, hθd, M, fun t ht => ?_⟩, fun p hp hk => ?_⟩
  · rcases le_abs.1 ht with h' | h'
    · exact hb t h'
    · exact ha t (by linarith)
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_filter.2 ⟨hp, by simp [hk]⟩ : p ∈ c d)
    have h2 : (c d')[i].2 = rename σ (c d)[i].2 := by
      have := List.getElem_of_eq h (i := i) (by simpa using hlen ▸ hi)
      rwa [List.getElem_map, List.getElem_map, List.getElem_map] at this
    rw [show θ (c d)[i].1 = (c d')[i].1 from hval ⟨i, hi⟩, ← h2]
    exact (List.mem_filter.1 (List.getElem_mem (hlen ▸ hi))).1

/-- In a word with all arrows rightward the standard resolution has the branch met first above. -/
theorem stdOver_of_allRight (h : AllRight d.word) {p q : ℝ × Pt} (hp : p ∈ d.pts) (hq : q ∈ d.pts)
    (e : p.2.name = q.2.name) (hlt : p.1 < q.1) : d.stdOver p.2.name = true := by
  suffices p.2.kind ≠ some true by simp [stdOver_eq hp hq e hlt, this]
  intro hk
  obtain ⟨A, B, hAB⟩ := List.append_of_mem hp
  obtain ⟨x, hx, hxn⟩ := mem_names.1
    (h (A.map Prod.snd) p.2 (B.map Prod.snd) (by simp [word, hAB]) hk)
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
  have hrp : r.1 < p.1 := by
    have hs := d.sorted
    rw [hAB, List.map_append, List.pairwise_append] at hs
    exact hs.2.2 r.1 (List.mem_map_of_mem hr) p.1 (by simp)
  rcases eq_of_name hp hq (hAB ▸ List.mem_append_left _ hr) hlt.ne e hxn.symm with rfl | rfl <;>
    linarith

/-- A point of a chord is at one of its two parameters. -/
theorem IsChordData.exists_of_none (hc : IsChordData d θ τ a s) {p : ℝ × Pt} (hp : p ∈ d.pts)
    (hk : p.2.kind = none) (hθ : StrictMono θ) :
    ∃ i, p.2.name = a i ∧ (p.1 = θ (τ.L i) ∨ p.1 = θ (τ.R i)) := by
  obtain ⟨i, -, hi⟩ := Finset.mem_image.1
    (hc.subset_image (mem_chd.2 ⟨p.2, List.mem_map_of_mem hp, hk, rfl⟩))
  refine ⟨i, hi.symm, ?_⟩
  rcases eq_of_name (hc.mem_left i) (hc.mem_right i) hp (hθ (τ.lt i)).ne rfl hi with rfl | rfl <;>
    simp

/-- In a descending drawing no arrow has a point on the interval before the first point of a
chord. -/
theorem IsChordData.lt_prev (hc : IsChordData d θ τ a s) (hd : IsDescending d.word)
    (hθ : StrictMono θ) {t : ℝ} {x : Pt} (ht : (θ t, x) ∈ d.pts) (hk : x.kind ≠ none) (M : ℝ)
    {i : Fin k} (hti : t < τ.L i) : t < τ.prev M i := by
  by_contra hle
  rw [not_lt] at hle
  obtain ⟨A, B, hAB⟩ := List.append_of_mem (hc.mem_left i)
  have hs := d.sorted
  rw [hAB, List.map_append, List.pairwise_append, List.map_cons, List.pairwise_cons] at hs
  obtain ⟨hsA, ⟨hsB, -⟩, hsAB⟩ := hs
  have hu : (θ t, x) ∈ A := by
    rw [hAB, List.mem_append, List.mem_cons] at ht
    rcases ht with h | h | h
    · exact h
    · exact absurd (congrArg (·.2.kind) h) hk
    · exact absurd (hsB _ (List.mem_map_of_mem h)) (hθ hti).not_gt
  obtain rfl | ⟨pre, y, rfl⟩ := List.eq_nil_or_concat A
  · simp at hu
  rw [List.concat_eq_append] at hAB hu hsA hsAB
  have hy : y ∈ d.pts := hAB ▸ by simp
  have hty : θ t ≤ y.1 := by
    rcases List.mem_append.1 hu with h | h
    · rw [List.map_append, List.pairwise_append] at hsA
      exact (hsA.2.2 _ (List.mem_map_of_mem h) y.1 (by simp)).le
    · exact (congrArg Prod.fst (List.mem_singleton.1 h)).le
  have hyL : y.1 < θ (τ.L i) := hsAB y.1 (by simp) _ (by simp)
  have hyk : y.2.kind ≠ none := fun h => by
    obtain ⟨j, -, hj⟩ := hc.exists_of_none hy h hθ
    obtain ⟨e, he, hye⟩ : ∃ e ∈ τ.ends, y.1 = θ e := by
      rcases hj with hj | hj
      · exact ⟨_, τ.mem_ends.2 ⟨j, .inl rfl⟩, hj⟩
      · exact ⟨_, τ.mem_ends.2 ⟨j, .inr rfl⟩, hj⟩
    have h1 := hθ.monotone ((τ.le_prev (M := M) he (hθ.lt_iff_lt.1 (hye ▸ hyL))).trans hle)
    exact hk (congrArg (·.2.kind) (eq_of_fst_eq ht hy (hty.antisymm (hye ▸ h1))) ▸ h)
  refine hd.2 ⟨pre.map Prod.snd, y.2, ⟨a i, none, s i⟩, B.map Prod.snd, by simp [word, hAB], hyk,
    rfl, fun hn => ?_⟩
  obtain ⟨_, hz, hzn⟩ := mem_names.1 hn
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hz
  have hrL : r.1 < θ (τ.L i) :=
    hsAB r.1 (List.mem_map_of_mem (List.mem_append_left _ hr)) _ (by simp)
  rcases eq_of_name (hc.mem_left i) (hc.mem_right i) (hAB ▸ by simp [hr] : r ∈ d.pts)
    (hθ (τ.lt i)).ne rfl hzn.symm with rfl | rfl
  · exact lt_irrefl _ hrL
  · exact lt_asymm (hθ (τ.lt i)) hrL

/-- The lifts of a descending drawing, in the parameter `θ`, resolve a descending diagram with the
chords and signs of the drawing. -/
theorem exists_isDescPlane (hθ : IsChange θ) (hd : IsDescending d.word)
    (hc : IsChordData d θ τ a s) :
    ∃ (M η : ℝ) (p : ℝ → ℝ × ℝ), IsDescPlane τ (fun i => ((s i : ℤ) : ℝ)) M η p ∧
      ∀ J ⊆ chd d.word, ∀ K L : LongKnot, d.IsLift (d.resolveOver J) K → (∀ t, L t = K (θ t)) →
        Resolves τ (fun i => decide (a i ∉ J)) p L := by
  classical
  have hm := strictMono_of_deriv_pos hθ.deriv_pos
  obtain ⟨R, hR⟩ := d.eq_line
  obtain ⟨R', hR'⟩ := hθ.eq_self
  -- the parameters of the points
  set T := (d.pts.map Prod.fst).toFinset.preimage θ hm.injective.injOn with hT
  have hmem : ∀ {t x}, (θ t, x) ∈ d.pts → t ∈ T := fun {t x} h => by
    simpa [hT] using ⟨x, h⟩
  obtain ⟨N, hN⟩ := (T.image fun t => |t|).exists_le
  have hN' : ∀ t ∈ T, |t| ≤ N := fun t ht => hN _ (Finset.mem_image_of_mem _ ht)
  set M := max (max R R') (max N 0) + 2 with hM
  have hMR : ∀ t, M ≤ |t| → R ≤ |t| ∧ R' ≤ |t| := fun t ht =>
    ⟨by linarith [le_max_left R R', le_max_left (max R R') (max N 0)],
      by linarith [le_max_right R R', le_max_left (max R R') (max N 0)]⟩
  have hMT : ∀ t ∈ T, -(M - 2) ≤ t ∧ t ≤ M - 2 := fun t ht => abs_le.1 <| by
    linarith [hN' t ht, le_max_left N 0, le_max_right (max R R') (max N 0)]
  have hLT : ∀ i, τ.L i ∈ T := fun i => hmem (hc.mem_left i)
  have hRT : ∀ i, τ.R i ∈ T := fun i => hmem (hc.mem_right i)
  -- a margin smaller than the distances of the points
  obtain ⟨η, hη, hη0, hη1⟩ : ∃ η : ℝ, (∀ t ∈ T, ∀ u ∈ T, t < u → t + η < u) ∧ 0 < η ∧ η < 1 := by
    have h : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ t ∈ T, ∀ u ∈ T, t < u → t + η < u :=
      (eventually_all_finset T).2 fun t _ => (eventually_all_finset T).2 fun u _ => by
        by_cases h : t < u
        · filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 h)] with η hη _
          linarith [hη.2]
        · exact .of_forall fun η h' => absurd h' h
    obtain ⟨η, h1, h2⟩ := (h.and (Ioo_mem_nhdsGT one_pos)).exists
    exact ⟨η, h1, h2⟩
  have hfree : ∀ {t x}, (θ t, x) ∈ d.pts → t ∈ τ.prohibited M η → x.kind = none := by
    intro t x hx hp
    by_contra hk
    have ht := hMT t (hmem hx)
    have hne : ∀ u, (∃ y : Pt, (θ u, y) ∈ d.pts ∧ y.kind = none) → t < u - η ∨ u + η < t := by
      rintro u ⟨y, hy, hyk⟩
      rcases lt_trichotomy t u with h | rfl | h
      · exact .inl (by linarith [hη t (hmem hx) u (hmem hy) h])
      · exact absurd (congrArg (·.2.kind) (eq_of_fst_eq hx hy rfl) ▸ hyk) hk
      · exact .inr (hη u (hmem hy) t (hmem hx) h)
    have hneL := fun i => hne (τ.L i) ⟨_, hc.mem_left i, rfl⟩
    have hneR := fun i => hne (τ.R i) ⟨_, hc.mem_right i, rfl⟩
    rcases hp with h | h | ⟨i, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · linarith
    · linarith
    · have h3 := hc.lt_prev hd hm hx hk M (i := i) (by rcases hneL i with h | h <;> linarith)
      rcases τ.prev_eq_or M i with e | ⟨e, -⟩
      · linarith
      · obtain ⟨j, e | e⟩ := τ.mem_ends.1 e
        · rcases hneL j with h | h <;> linarith
        · rcases hneR j with h | h <;> linarith
    · rcases hneR i with h | h <;> linarith
  let ℓ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ :=
    (EuclideanSpace.proj (0 : Fin 2)).prod (EuclideanSpace.proj (1 : Fin 2))
  have hℓ : Function.Injective ℓ := fun x y e => by
    ext i
    fin_cases i
    · exact congrArg Prod.fst e
    · exact congrArg Prod.snd e
  let p : ℝ → ℝ × ℝ := fun t => ℓ (d.curve (θ t))
  have hpd : ∀ t, deriv p t = deriv θ t • ℓ (deriv d.curve (θ t)) := fun t => by
    have h := ℓ.hasFDerivAt.comp_hasDerivAt t ((d.contDiff.differentiable
      (by simp) _).hasDerivAt.scomp t (hθ.contDiff.differentiable (by simp) t).hasDerivAt)
    rw [map_smul] at h
    exact h.deriv
  have hpne : ∀ t, deriv p t ≠ 0 := fun t => by
    rw [hpd]
    exact smul_ne_zero (hθ.deriv_pos t).ne' ((map_ne_zero_iff ℓ hℓ).2 (d.deriv_ne_zero _))
  have hmeet : ∀ {t u}, t ≠ u → p t = p u →
      ∃ x y, (θ t, x) ∈ d.pts ∧ (θ u, y) ∈ d.pts ∧ x.name = y.name := fun {t u} hne e => by
    obtain ⟨x, hx, y, hy, h1, h2, hn⟩ := (d.meet _ _ (hm.injective.ne hne)).1 (hℓ e)
    exact ⟨x.2, y.2, h1 ▸ hx, h2 ▸ hy, hn⟩
  have hpair : ∀ {t u x y}, t ≠ u → (θ t, x) ∈ d.pts → (θ u, y) ∈ d.pts → x.name = y.name →
      x.kind = none → IsPair τ t u := by
    intro t u x y hne hx hy e hk
    obtain ⟨i, hi, hxe⟩ := hc.exists_of_none hx hk hm
    have hye := eq_of_name (hc.mem_left i) (hc.mem_right i) hy (hm (τ.lt i)).ne rfl
      (hi.symm.trans e)
    simp only [Prod.mk.injEq, hm.injective.eq_iff] at hxe hye
    rcases hxe with rfl | rfl <;> rcases hye with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact absurd rfl hne
    · exact ⟨i, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨i, .inr ⟨rfl, rfl⟩⟩
    · exact absurd rfl hne
  refine ⟨M, η, p, ⟨ℓ.contDiff.comp (d.contDiff.comp hθ.contDiff), hη0, ⟨?_, fun i => ?_⟩,
    fun t ht => ?_, fun i => ?_, fun i => ?_, fun t ht u e => ?_, fun t _ => hpne t⟩,
    fun J hJ K L hK hL => ⟨fun t => ?_, fun i => ?_, fun t u htu e => ?_, fun t => .inl (hpne t)⟩⟩
  · linarith [le_max_right N 0, le_max_right (max R R') (max N 0)]
  · exact ⟨by linarith [(hMT _ (hLT i)).1], by linarith [(hMT _ (hRT i)).2]⟩
  · simp [p, ℓ, hR' t (hMR t ht).2, hR t (hMR t ht).1]
  · exact congrArg ℓ ((d.meet _ _ (hm (τ.lt i)).ne).2
      ⟨_, hc.mem_left i, _, hc.mem_right i, rfl, rfl, rfl⟩)
  · have h := mul_pos (mul_pos (hθ.deriv_pos (τ.L i)) (hθ.deriv_pos (τ.R i)))
      (d.sign_det _ (hc.mem_left i) _ (hc.mem_right i) rfl (hm (τ.lt i)))
    refine h.trans_eq ?_
    simp only [hpd, det2, Diagram.planeDet, firstSign, ℓ]
    simp
    ring
  · rcases eq_or_ne u t with rfl | hne
    · exact .inl rfl
    obtain ⟨x, y, hx, hy, hn⟩ := hmeet hne.symm e.symm
    exact .inr (hpair hne.symm hx hy hn (hfree hx ht))
  · simp [p, ℓ, ← hK.1, hL, LongKnot.proj, Diagram.vertProj]
  · have h := hK.2 _ (hc.mem_left i) _ (hc.mem_right i) rfl (hm (τ.lt i))
    have h' := stdOver_of_allRight hd.1 (hc.mem_left i) (hc.mem_right i) rfl (hm (τ.lt i))
    simp only [resolveOver] at h h'
    simpa [hL, h'] using h
  · obtain ⟨x, y, hx, hy, hn⟩ := hmeet htu.ne e
    refine or_iff_not_imp_left.2 fun hnp => ?_
    have hxJ : x.name ∉ J := fun hxJ => by
      obtain ⟨w, hw, hwk, hwn⟩ := mem_chd.1 (hJ hxJ)
      exact hnp (hpair htu.ne hx hy hn
        ((d.isValid.kind_none_iff hw (List.mem_map_of_mem hx) hwn).1 hwk))
    have h := hK.2 _ hx _ hy hn (hm htu)
    have h' := stdOver_of_allRight hd.1 hx hy hn (hm htu)
    simp only [resolveOver] at h h'
    simpa [hL, h', hxJ] using h

/-- **Descending drawings with the same chord diagram have the same value.** -/
theorem value_eq {A : Type*} [AddCommGroup A] {v : LongKnot → A}
    (hv : ∀ K K' : LongKnot, K.Isotopic K' → v K = v K') (h : IsDescending d.word)
    (h' : IsDescending d'.word) (hr : Renamed (skel d.word) (skel d'.word)) :
    d.value v = d'.value v := by
  classical
  obtain ⟨σ, hσ⟩ := hr
  obtain ⟨θ, hθ, hmem⟩ := exists_isChange hσ
  obtain ⟨k, τ, a, s, hc⟩ := exists_isChordData d
  have hchd : chd d'.word = (chd d.word).image σ :=
    (congrArg names hσ).trans (names_map_rename (skel d.word))
  have hc' : IsChordData d' θ τ (fun i => σ (a i)) s :=
    ⟨fun i => hmem _ (hc.mem_left i) rfl, fun i => hmem _ (hc.mem_right i) rfl, by
      rw [hchd]
      exact (Finset.image_subset_image hc.subset_image).trans_eq Finset.image_image⟩
  obtain ⟨M, η, p, hp, hres⟩ := exists_isDescPlane
    ⟨contDiff_id, fun t => by simp, 0, fun t _ => rfl⟩ h hc
  obtain ⟨M', η', p', hp', hres'⟩ := exists_isDescPlane hθ h' hc'
  have hsign : d'.chordSign = d.chordSign := by
    rw [chordSign, hchd, Finset.prod_image σ.injective.injOn, chordSign]
    refine Finset.prod_congr rfl fun c hcd => ?_
    obtain ⟨x, hx, hk, rfl⟩ := mem_chd.1 hcd
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
    exact congrArg _ ((getD_sign (List.mem_map_of_mem (hmem r hr hk))).trans (getD_sign hx).symm)
  rw [value, value, hsign, hchd, Finset.powerset_image,
    Finset.sum_image (Finset.image_injective σ.injective).injOn]
  refine congrArg _ (Finset.sum_congr rfl fun J hJ => ?_)
  rw [Finset.card_image_of_injective _ σ.injective]
  have hK := (d.exists_isLift (d.resolveOver J)).choose_spec
  have hK' := (d'.exists_isLift (d'.resolveOver (J.image σ))).choose_spec
  obtain ⟨L, hL, hiso⟩ := exists_comp (d'.exists_isLift (d'.resolveOver (J.image σ))).choose hθ
  refine congrArg _ (hv _ _ (.trans ?_ hiso.symm))
  refine isotopic_of_isDescPlane hp hp'
    (hres J (Finset.mem_powerset.1 hJ) _ _ hK fun t => rfl) ?_
  simpa [σ.injective.eq_iff] using hres' (J.image σ)
    (hchd ▸ Finset.image_subset_image (Finset.mem_powerset.1 hJ)) _ L hK' hL

end SharedLemmas.DescendingDrawing
