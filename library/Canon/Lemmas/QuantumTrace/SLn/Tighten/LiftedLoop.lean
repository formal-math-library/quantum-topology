/-
Closed curves given by their pieces in the faces, and the routes of their free homotopy classes.
-/
import Canon.Lemmas.QuantumTrace.SLn.Tighten.FacePaths
import Canon.Lemmas.QuantumTrace.SLn.Tighten.LoopClass

/-!
# The route of a closed curve cut at the edges

A closed curve which is cut at the times `t 0, …, t m = t 0 + 1` into pieces, each the image of a
path of one triangle from a side to a side, is freely homotopic to the closed route of its steps.

## Main definitions

* `Surface.IdealTriangulation.IsLiftedLoop`: a closed curve cut into pieces of the faces.

## Main statements

* `Surface.IdealTriangulation.IsLiftedLoop.exists_route`: the class of a period is the conjugate
  of the class of the route of the steps.
* `Surface.IdealTriangulation.IsLiftedLoop.homotopic_of_steps_eq`: curves with the same steps are
  freely homotopic.
-/

open Set unitInterval

noncomputable section

namespace Surface

/-- The segment between two points of a side runs in that side: it is the segment of the
parameters. -/
theorem trianglePath_sideAt {x : idealTriangle} {k : Fin 3} (hx : (x : Fin 3 → ℝ) (k + 2) = 0)
    (t : I) : (trianglePath x (triangleMid k) t : Fin 3 → ℝ) =
      sideAt k ((1 - (t : ℝ)) * (x : Fin 3 → ℝ) (k + 1) + (t : ℝ) * (1 / 2)) := by
  have h := eq_sideAt x.2 hx
  rw [show (trianglePath x (triangleMid k) t : Fin 3 → ℝ) =
    (1 - (t : ℝ)) • (x : Fin 3 → ℝ) + (t : ℝ) • sideAt k (1 / 2) from rfl]
  refine fin3_ext_cyclic k ?_ ?_ ?_ <;>
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sideAt_self, sideAt_add_one,
      sideAt_add_two]
  · rw [congrFun h k, sideAt_self]
    ring
  · rw [hx]
    ring

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {F E : Type*} (lam : IdealTriangulation S F E)

/-- The class of the image of the segment between two points of a face, between any names of
their images. -/
def pathIn (f : F) (x y : idealTriangle) {p q : S} (hp : p = lam.faceMap f x)
    (hq : q = lam.faceMap f y) : Path.Homotopic.Quotient p q :=
  .mk (((trianglePath x y).map (lam.continuous_faceMap f)).cast hp hq)

/-- A path of the surface which is the image of a path of a face has the class of the segment. -/
theorem eq_pathIn (f : F) {x y : idealTriangle} {p q : S} (hp : p = lam.faceMap f x)
    (hq : q = lam.faceMap f y) (P : Path p q) (η : Path x y)
    (h : ∀ t, P t = lam.faceMap f (η t)) :
    Path.Homotopic.Quotient.mk P = lam.pathIn f x y hp hq := by
  subst hp hq
  have hP : P = η.map (lam.continuous_faceMap f) := Path.ext (funext h)
  rw [hP, faceClass_eq]
  exact congrArg _ (Path.ext rfl)

/-- Segments in one face which follow each other. -/
theorem pathIn_trans (f : F) {x y z : idealTriangle} {p q r : S} (hp : p = lam.faceMap f x)
    (hq : q = lam.faceMap f y) (hr : r = lam.faceMap f z) :
    (lam.pathIn f x y hp hq).trans (lam.pathIn f y z hq hr) = lam.pathIn f x z hp hr := by
  subst hp hq hr
  simpa [pathIn, faceClass] using lam.faceClass_trans f x y z

/-- The segment backwards. -/
theorem pathIn_symm (f : F) {x y : idealTriangle} {p q : S} (hp : p = lam.faceMap f x)
    (hq : q = lam.faceMap f y) :
    (lam.pathIn f x y hp hq).symm = lam.pathIn f y x hq hp := by
  refine (Path.Homotopic.Quotient.mk_symm _).symm.trans ?_
  exact lam.eq_pathIn f hq hp _ (trianglePath x y).symm fun t => rfl

/-- The segment between the midpoints of two sides is the segment of the step. -/
theorem pathIn_mid (f : F) (a b : Fin 3) :
    lam.pathIn f (triangleMid a) (triangleMid b) rfl rfl = lam.segClass f a b := by
  exact congrArg Path.Homotopic.Quotient.mk (Path.ext rfl)

/-- On two glued sides the segments to the midpoints have the same class. -/
theorem pathIn_mate {f g : F} {b a : Fin 3} (hm : lam.IsMate (f, b) (g, a)) {x x' : idealTriangle}
    (hx : (x : Fin 3 → ℝ) (b + 2) = 0) (hx' : (x' : Fin 3 → ℝ) (a + 2) = 0) {p q : S}
    (hp : p = lam.faceMap f x) (hp' : p = lam.faceMap g x') (hq : q = lam.sideMid (f, b))
    (hq' : q = lam.sideMid (g, a)) :
    lam.pathIn f x (triangleMid b) hp hq = lam.pathIn g x' (triangleMid a) hp' hq' := by
  have hpar : (x' : Fin 3 → ℝ) (a + 1) = 1 - (x : Fin 3 → ℝ) (b + 1) := by
    rcases lam.faceMap_eq_faceMap_iff.1 (hp.symm.trans hp') with ⟨hf, hxx⟩ | h
    · subst hf hxx
      exact absurd (congrArg (Prod.mk f) (side_unique x.2 hx hx')) hm.1
    · obtain ⟨k, l, -, -, hk, hl, -, h2⟩ := h
      obtain rfl := side_unique x.2 hk hx
      obtain rfl := side_unique x'.2 hl hx'
      have hs := idealTriangle_sum x.2 k
      simp only at h2
      rw [h2]
      linarith
  refine lam.eq_pathIn g hp' hq' _ (trianglePath x' (triangleMid a)) fun t => ?_
  refine lam.faceMap_eq_faceMap_iff.2 (Or.inr ⟨b, a, hm.1, hm.2, ?_, ?_, ?_, ?_⟩) <;>
    simp only [trianglePath_sideAt hx, trianglePath_sideAt hx', sideAt_self, sideAt_add_one,
      sideAt_add_two, hpar] <;> ring

/-- Two routes with the same steps between the same points have the same class. -/
theorem IsRoute.class_eq {x y : S} {l : List (F × Fin 3 × Fin 3)}
    {φ φ' : Path.Homotopic.Quotient x y} (h : lam.IsRoute x y l φ)
    (h' : lam.IsRoute x y l φ') : φ = φ' := by
  suffices H : ∀ (x' : S) (ψ : Path.Homotopic.Quotient x' y), lam.IsRoute x' y l ψ →
      ∀ hx : x = x', φ = ψ.cast hx rfl by
    simpa using H x φ' h' rfl
  clear h' φ'
  induction h with
  | nil =>
    rintro x' ψ h' rfl
    simpa using h'.class_of_nil.symm
  | cons f a b hl h ih =>
    rename_i y l φ
    intro x' ψ h' hx
    generalize hL : (f, a, b) :: l = M at h'
    cases h' with
    | nil => simp at hL
    | cons g a' b' hl' h' =>
      rename_i l' ψ'
      simp only [List.cons.injEq, Prod.mk.injEq] at hL
      obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := hL
      obtain rfl : φ = ψ' := by simpa using ih _ ψ' h' rfl
      simp

/-- The curve `γ`, of period `1`, is cut at the times `t j` into `m` pieces: the piece `j` is the
image in the face `f j` of a path `y j` from the side `a j` to the side `b j`, and the side `b j`
of `f j` is glued to the side `a (j + 1)` of `f (j + 1)`; the data of `j = m` repeat those of
`0`. -/
structure IsLiftedLoop (γ : ℝ → S) (m : ℕ) (t : ℕ → ℝ) (f : ℕ → F) (a b : ℕ → Fin 3)
    (y : ℕ → ℝ → Fin 3 → ℝ) : Prop where
  /-- The curve is continuous. -/
  continuous : Continuous γ
  /-- The curve has period `1`. -/
  periodic : Function.Periodic γ 1
  /-- There is a piece. -/
  pos : 0 < m
  /-- The cut times increase. -/
  lt : ∀ j, t j < t (j + 1)
  /-- The pieces fill one period. -/
  t_m : t m = t 0 + 1
  /-- The first face comes again. -/
  f_m : f m = f 0
  /-- The first side comes again. -/
  a_m : a m = a 0
  /-- The lifts are continuous. -/
  continuousOn : ∀ j, ContinuousOn (y j) (Icc (t j) (t (j + 1)))
  /-- The pieces are the images of their lifts. -/
  lift : ∀ j, ∀ s ∈ Icc (t j) (t (j + 1)),
    ∃ h : y j s ∈ idealTriangle, lam.faceMap (f j) ⟨y j s, h⟩ = γ s
  /-- The piece `j` starts on the side `a j`. -/
  start : ∀ j, y j (t j) (a j + 2) = 0
  /-- The piece `j` ends on the side `b j`. -/
  stop : ∀ j, y j (t (j + 1)) (b j + 2) = 0
  /-- Consecutive pieces lie on the two sides of an edge. -/
  mate : ∀ j, lam.IsMate (f j, b j) (f (j + 1), a (j + 1))
  /-- The lift at the end of the period is that at its beginning. -/
  y_m : y m (t m) = y 0 (t 0)

/-- The list of the steps of a cut curve. -/
def steps (m : ℕ) (f : ℕ → F) (a b : ℕ → Fin 3) : List (F × Fin 3 × Fin 3) :=
  (List.range m).map fun j => (f j, a j, b j)

namespace IsLiftedLoop

variable {lam} {γ : ℝ → S} {m : ℕ} {t : ℕ → ℝ} {f : ℕ → F} {a b : ℕ → Fin 3}
  {y : ℕ → ℝ → Fin 3 → ℝ}

/-- The steps of a cut curve close up. -/
theorem closesUp (h : lam.IsLiftedLoop γ m t f a b y) : lam.ClosesUp (steps m f a b) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.pos.ne'
  intro s hs s' hs'
  have h1 : s = (f n, a n, b n) := by
    rw [steps, List.range_succ, List.map_append] at hs
    simpa [eq_comm] using hs
  have h2 : s' = (f 0, a 0, b 0) := by
    rw [steps, List.range_succ_eq_map] at hs'
    simpa [eq_comm] using hs'
  subst h1 h2
  have := h.mate n
  rwa [h.f_m, h.a_m] at this

/-- The steps of a cut curve are at least one. -/
theorem steps_ne_nil (h : lam.IsLiftedLoop γ m t f a b y) : steps m f a b ≠ [] := by
  simp [steps, h.pos.ne']

/-- **The route of a cut curve.**  The class of a period of the curve is conjugate to the class
of the closed route of its steps. -/
theorem exists_route (h : lam.IsLiftedLoop γ m t f a b y) :
    ∃ (c : Path.Homotopic.Quotient (γ (t 0)) (lam.sideMid (f 0, a 0)))
      (φ : Path.Homotopic.Quotient (lam.sideMid (f 0, a 0)) (lam.sideMid (f 0, a 0)))
      (p : Path (γ (t 0)) (γ (t 0))),
      lam.IsRoute _ _ (steps m f a b) φ ∧ (∀ s : I, p s = γ (t 0 + s)) ∧
        Path.Homotopic.Quotient.mk p = c.trans (φ.trans c.symm) := by
  have hmem : ∀ j, ∀ s ∈ Icc (t j) (t (j + 1)), y j s ∈ idealTriangle := fun j s hs =>
    (h.lift j s hs).1
  let P : ∀ j, idealTriangle := fun j => ⟨y j (t j), hmem j _ ⟨le_rfl, (h.lt j).le⟩⟩
  let Q : ∀ j, idealTriangle := fun j => ⟨y j (t (j + 1)), hmem j _ ⟨(h.lt j).le, le_rfl⟩⟩
  have hP : ∀ j, γ (t j) = lam.faceMap (f j) (P j) := fun j =>
    (h.lift j _ ⟨le_rfl, (h.lt j).le⟩).2.symm
  have hQ : ∀ j, γ (t (j + 1)) = lam.faceMap (f j) (Q j) := fun j =>
    (h.lift j _ ⟨(h.lt j).le, le_rfl⟩).2.symm
  let c : ∀ j, Path.Homotopic.Quotient (γ (t j)) (lam.sideMid (f j, a j)) := fun j =>
    lam.pathIn (f j) (P j) (triangleMid (a j)) (hP j) rfl
  have hmid : ∀ j, lam.sideMid (f j, b j) = lam.sideMid (f (j + 1), a (j + 1)) := fun j =>
    lam.sideMid_eq (h.mate j).1 (h.mate j).2
  -- the piece `j`
  have hpiece : ∀ j, AddCircle.intervalClass γ h.continuous (t j) (t (j + 1)) =
      (c j).trans ((lam.pathIn (f j) (triangleMid (a j)) (triangleMid (b j)) rfl
        (hmid j).symm).trans (c (j + 1)).symm) := by
    intro j
    have hseg : ∀ s : I, Path.segment (t j) (t (j + 1)) s ∈ Icc (t j) (t (j + 1)) := by
      intro s
      rw [Path.segment_apply, AffineMap.lineMap_apply]
      simp only [vsub_eq_sub, smul_eq_mul, vadd_eq_add]
      have h1 := h.lt j
      constructor <;> nlinarith [s.2.1, s.2.2]
    let η : Path (P j) (Q j) :=
      { toFun := fun s => ⟨y j (Path.segment (t j) (t (j + 1)) s), hmem j _ (hseg s)⟩
        continuous_toFun := Continuous.subtype_mk
          ((h.continuousOn j).comp_continuous (Path.segment _ _).continuous hseg) _
        source' := Subtype.ext (by simp [P])
        target' := Subtype.ext (by simp [Q]) }
    have h1 : AddCircle.intervalClass γ h.continuous (t j) (t (j + 1)) =
        lam.pathIn (f j) (P j) (Q j) (hP j) (hQ j) :=
      lam.eq_pathIn (f j) (hP j) (hQ j) _ η fun s => ((h.lift j _ (hseg s)).2).symm
    have h2 : c (j + 1) = lam.pathIn (f j) (Q j) (triangleMid (b j)) (hQ j) (hmid j).symm :=
      (lam.pathIn_mate (h.mate j) (h.stop j) (h.start (j + 1)) (hQ j) (hP (j + 1))
        (hmid j).symm rfl).symm
    have h3 := (congrArg Path.Homotopic.Quotient.symm h2).trans (lam.pathIn_symm (f j) _ _)
    refine h1.trans (Eq.symm ((congrArg (fun z => (c j).trans ((lam.pathIn (f j) _ _ rfl
      (hmid j).symm).trans z)) h3).trans ?_))
    exact (congrArg (fun z => (c j).trans z) (lam.pathIn_trans (f j) _ _ _)).trans
      (lam.pathIn_trans (f j) _ _ _)
  -- the first `n` pieces
  have hind : ∀ n, ∃ φ : Path.Homotopic.Quotient (lam.sideMid (f 0, a 0)) (lam.sideMid (f n, a n)),
      lam.IsRoute _ _ (steps n f a b) φ ∧
        AddCircle.intervalClass γ h.continuous (t 0) (t n) = (c 0).trans (φ.trans (c n).symm) := by
    intro n
    induction n with
    | zero =>
      refine ⟨.refl _, IsRoute.nil _, ?_⟩
      rw [AddCircle.intervalClass_self, Path.Homotopic.Quotient.refl_trans,
        Path.Homotopic.Quotient.trans_symm]
    | succ n ih =>
      obtain ⟨φ, hφ, heq⟩ := ih
      refine ⟨φ.trans (lam.pathIn (f n) (triangleMid (a n)) (triangleMid (b n)) rfl (hmid n).symm),
        ?_, ?_⟩
      · rw [steps, List.range_succ, List.map_append]
        refine hφ.append ?_ ?_
        · have h1 : ∀ (z : S) (hz : z = lam.sideMid (f n, b n)),
              lam.IsRoute (lam.sideMid (f n, a n)) z [(f n, a n, b n)]
                (lam.pathIn (f n) (triangleMid (a n)) (triangleMid (b n)) rfl hz) := by
            rintro z rfl
            have h2 := IsRoute.cons (lam := lam) (f n) (a n) (b n) (l := []) (by simp)
              (IsRoute.nil _)
            rw [Path.Homotopic.Quotient.trans_refl] at h2
            exact (lam.pathIn_mid (f n) (a n) (b n)).symm ▸ h2
          exact h1 _ (hmid n).symm
        · intro s hs s' hs'
          obtain rfl : s' = (f n, a n, b n) := by simpa [eq_comm] using hs'
          rcases n with _ | k
          · simp [steps] at hs
          · obtain rfl : s = (f k, a k, b k) := by
              rw [steps, List.range_succ, List.map_append] at hs
              simpa [eq_comm] using hs
            exact h.mate k
      · rw [← AddCircle.intervalClass_trans γ h.continuous (t 0) (t n) (t (n + 1)), heq, hpiece n]
        simp only [Path.Homotopic.Quotient.trans_assoc]
        refine congrArg _ (congrArg _ ?_)
        refine (Path.Homotopic.Quotient.trans_assoc _ _ _).symm.trans ?_
        exact (congrArg (fun z => Path.Homotopic.Quotient.trans z _)
          (Path.Homotopic.Quotient.symm_trans (c n))).trans
            (Path.Homotopic.Quotient.refl_trans _)
  obtain ⟨φ, hφ, heq⟩ := hind m
  -- close up
  have hend : γ (t 0) = γ (t m) := by rw [h.t_m, h.periodic]
  have hmid' : lam.sideMid (f 0, a 0) = lam.sideMid (f m, a m) := by rw [h.f_m, h.a_m]
  have hclose : ∀ {z w : S} (hz : z = γ (t m)) (hw : w = lam.sideMid (f m, a m)),
      ∀ (ψ : Path.Homotopic.Quotient (lam.sideMid (f 0, a 0)) w),
      ψ = φ.cast rfl hw → ((AddCircle.intervalClass γ h.continuous (t 0) (t m)).cast rfl hz) =
        (c 0).trans (ψ.trans ((c m).cast hz hw).symm) := by
    rintro z w rfl rfl ψ rfl
    simpa using heq
  have hcm : (c m).cast hend hmid' = c 0 := by
    have h1 : P m = P 0 := Subtype.ext h.y_m
    have h2 : ∀ (g : F) (k : Fin 3) (x : idealTriangle), g = f 0 → k = a 0 → x = P 0 →
        ∀ (e₁ : γ (t 0) = lam.faceMap g x) (e₂ : lam.sideMid (f 0, a 0) = lam.sideMid (g, k)),
        lam.pathIn g x (triangleMid k) e₁ e₂ = c 0 := by
      rintro g k x rfl rfl rfl e₁ e₂
      rfl
    refine Eq.trans ?_ (h2 (f m) (a m) (P m) h.f_m h.a_m h1 (hend.trans (hP m)) hmid')
    exact (Path.Homotopic.Quotient.mk_cast _ _ _).symm.trans (congrArg _ (Path.ext rfl))
  refine ⟨c 0, φ.cast rfl hmid', ((Path.segment (t 0) (t m)).map h.continuous).cast rfl hend,
    ?_, fun s => ?_, ?_⟩
  · have h1 : ∀ w (hw : w = lam.sideMid (f m, a m)),
        lam.IsRoute (lam.sideMid (f 0, a 0)) w (steps m f a b) (φ.cast rfl hw) := by
      rintro w rfl
      simpa using hφ
    exact h1 _ hmid'
  · show γ (Path.segment (t 0) (t m) s) = γ (t 0 + s)
    rw [Path.segment_apply, AffineMap.lineMap_apply, h.t_m]
    congr 1
    simp [add_comm]
  · rw [Path.Homotopic.Quotient.mk_cast]
    refine (hclose hend hmid' (φ.cast rfl hmid') rfl).trans ?_
    rw [hcm]

/-- A closed curve cut into pieces is freely homotopic to every closed curve a period of which
is conjugate to the route of its steps. -/
theorem homotopic_of_steps_eq {α β : C(AddCircle (1 : ℝ), S)} {γ' : ℝ → S} {m' : ℕ}
    {t' : ℕ → ℝ} {f' : ℕ → F} {a' b' : ℕ → Fin 3} {y' : ℕ → ℝ → Fin 3 → ℝ}
    (h : lam.IsLiftedLoop γ m t f a b y) (h' : lam.IsLiftedLoop γ' m' t' f' a' b' y')
    (hα : ∀ s : ℝ, γ s = α (s : AddCircle (1 : ℝ)))
    (hβ : ∀ s : ℝ, γ' s = β (s : AddCircle (1 : ℝ)))
    (hl : steps m f a b = steps m' f' a' b') : α.Homotopic β := by
  obtain ⟨c, φ, p, hφ, hp, hpc⟩ := h.exists_route
  obtain ⟨c', φ', p', hφ', hp', hpc'⟩ := h'.exists_route
  have hend : lam.sideMid (f 0, a 0) = lam.sideMid (f' 0, a' 0) := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.pos.ne'
    obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero h'.pos.ne'
    simp only [steps, List.range_succ_eq_map, List.map_cons, List.cons.injEq,
      Prod.mk.injEq] at hl
    rw [hl.1.1, hl.1.2.1]
  have key : ∀ (x : S) (ψ : Path.Homotopic.Quotient x x)
      (d : Path.Homotopic.Quotient (γ' (t' 0)) x), x = lam.sideMid (f 0, a 0) →
      lam.IsRoute x x (steps m f a b) ψ →
      Path.Homotopic.Quotient.mk p' = d.trans (ψ.trans d.symm) → α.Homotopic β := by
    rintro x ψ d rfl hψ hd
    obtain rfl := IsRoute.class_eq lam hφ hψ
    refine AddCircle.homotopic_of_conj (fun s => (hp s).trans (hα _))
      (fun s => (hp' s).trans (hβ _)) (c.trans d.symm) ?_
    rw [hpc, hd]
    induction c using Path.Homotopic.Quotient.ind with | mk c => ?_
    induction d using Path.Homotopic.Quotient.ind with | mk d => ?_
    simp only [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_symm,
      Path.trans_symm, Path.symm_symm]
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.trans_assoc]
    rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk d).symm,
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans,
      ← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk d).symm,
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
  exact key _ φ' c' hend.symm (hl ▸ hφ') hpc'

end IsLiftedLoop

end IdealTriangulation

end Surface
