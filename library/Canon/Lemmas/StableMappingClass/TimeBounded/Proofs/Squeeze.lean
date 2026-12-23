import Canon.CobordismProgram.CobordismCategory.Proofs.Levels.Simplices
import Canon.Lemmas.StableMappingClass.TimeBounded.GraphMove
import Canon.Lemmas.StableMappingClass.TimeBounded.TimeMap

/-!
# Squeezing families of bordisms in time

For values `c` at the vertices, the times of a family over the extended simplex are squeezed with
the weight `w = LongCuts.time c`, the smooth step of the affine function with these values.  The
objects keep their manifolds, the bordisms are pulled back along the inverse of the squeezing.
This is a functor on the category of families; it is natural in the simplex, the identity for
`c = 0`, has bounded times for `c = 1`, and keeps positive boundary.

## Main definitions

* `StableMappingClass.TimeBounded.squeezeFunctor c`

## Main results

* `StableMappingClass.TimeBounded.squeezeFunctor_pullback`
* `StableMappingClass.TimeBounded.squeezeFunctor_zero`
* `StableMappingClass.TimeBounded.isPositive_squeeze`
-/

open Bundle CategoryTheory HigherBord CobordismProgram CobordismProgram.LongManifold Set

open scoped ContDiff

noncomputable section

namespace StableMappingClass.TimeBounded

variable {l m : ℕ}

/-- The weight of the squeezing at a parameter. -/
def weight (c : Fin (l + 1) → ℝ) (s : ExtSimplex l) : ℝ :=
  LongCuts.time c s.1

/-- The weight is not negative. -/
theorem weight_nonneg (c : Fin (l + 1) → ℝ) (s : ExtSimplex l) : 0 ≤ weight c s :=
  Real.smoothTransition.nonneg _

/-- The ambient weight is smooth. -/
theorem contDiff_time (c : Fin (l + 1) → ℝ) : ContDiff ℝ ∞ (LongCuts.time c) :=
  Real.smoothTransition.contDiff.comp (contDiff_comp_retraction (ExtSimplex.isSmooth_affine c))

/-- The weight is natural in the extended simplex. -/
theorem weight_map (f : Fin (m + 1) → Fin (l + 1)) (c : Fin (l + 1) → ℝ) (s : ExtSimplex m) :
    weight c (ExtSimplex.map f s) = weight (c ∘ f) s :=
  LongCuts.time_map f c s

/-- The weight of the values one is one. -/
theorem weight_one (s : ExtSimplex l) : weight (fun _ => 1) s = 1 :=
  LongCuts.time_one s

/-- The weight of the values zero is zero. -/
theorem weight_zero (s : ExtSimplex l) : weight (fun _ => 0) s = 0 := by
  rw [weight, LongCuts.time, ExtSimplex.affine_zero, Real.smoothTransition.zero]

/-- The inverse of the squeezing, as a map of heights. -/
def stretchMap (c : Fin (l + 1) → ℝ) (u : ℝ) (e : Fin (l + 1) → ℝ) : ℝ :=
  stretch (LongCuts.time c e) u

/-- The slope of the inverse of the squeezing. -/
def stretchMapSlope (c : Fin (l + 1) → ℝ) (u : ℝ) (e : Fin (l + 1) → ℝ) : ℝ :=
  stretchSlope (LongCuts.time c e) u

variable {X : Type} {F : Type} {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] {d : ℕ} {A B C : CobObj F E d l}

/-- The squeezed object: squeezed times, the same manifolds. -/
def squeezeObj (c : Fin (l + 1) → ℝ) (A : CobObj F E d l) : CobObj F E d l where
  time s := squeeze (weight c s) (A.time s)
  isSmooth_time := ⟨fun e => squeeze (LongCuts.time c e) (A.time (simplexRetraction l e)),
    contDiff_squeeze (contDiff_time c) (fun _ => Real.smoothTransition.nonneg _)
      (contDiff_comp_retraction A.isSmooth_time),
    fun s => congrArg (fun t => squeeze (weight c s) (A.time t)) (simplexRetraction_self s)⟩
  cylinder := A.cylinder
  translate_mem := A.translate_mem
  isFamily := A.isFamily

/-- Squeezing times is order preserving. -/
theorem squeezeObj_time_le (c : Fin (l + 1) → ℝ) {s : ExtSimplex l}
    (h : A.time s ≤ B.time s) : (squeezeObj c A).time s ≤ (squeezeObj c B).time s :=
  (squeeze_strictMono (weight_nonneg c s)).monotone h

/-- Between two squeezed times the inverse lies between the two times. -/
theorem stretch_mem_Icc {τ a b y : ℝ} (hτ : 0 ≤ τ) (h1 : squeeze τ a ≤ y)
    (h2 : y ≤ squeeze τ b) : a ≤ stretch τ y ∧ stretch τ y ≤ b := by
  have h := squeeze_stretch (one_sub_mul_sq_pos hτ h1 h2)
  constructor
  · rw [← (squeeze_strictMono hτ).le_iff_le, h]
    exact h1
  · rw [← (squeeze_strictMono hτ).le_iff_le, h]
    exact h2

/-- The squeezed graph of a morphism: the pullback of its long manifold between the squeezed
ends. -/
def squeezeGraph (c : Fin (l + 1) → ℝ) (f : A ⟶ B) : Set (GraphInf F E 1 l) :=
  graphMove (stretchMap c) (stretchMapSlope c) (longGraph f) ∩
    {z | (squeezeObj c A).time (graphParam z) ≤ graphTime z ∧
      graphTime z ≤ (squeezeObj c B).time (graphParam z)}

/-- A margin for the inverse between two times. -/
def margin (c : Fin (l + 1) → ℝ) (A B : CobObj F E d l) (e : Fin (l + 1) → ℝ) : ℝ :=
  ((1 + LongCuts.time c e * A.time (simplexRetraction l e) ^ 2) *
    (1 + LongCuts.time c e * B.time (simplexRetraction l e) ^ 2))⁻¹

/-- The margin is positive. -/
theorem margin_pos (c : Fin (l + 1) → ℝ) (A B : CobObj F E d l) (e : Fin (l + 1) → ℝ) :
    0 < margin c A B e := by
  have h := Real.smoothTransition.nonneg (ExtSimplex.affine c (simplexRetraction l e))
  unfold margin LongCuts.time
  positivity

/-- The margin is smooth. -/
theorem contDiff_margin (c : Fin (l + 1) → ℝ) (A B : CobObj F E d l) :
    ContDiff ℝ ∞ (margin c A B) :=
  ((contDiff_const.add ((contDiff_time c).mul
      ((contDiff_comp_retraction A.isSmooth_time).pow 2))).mul
    (contDiff_const.add ((contDiff_time c).mul
      ((contDiff_comp_retraction B.isSmooth_time).pow 2)))).inv
    fun e => (inv_pos.1 (margin_pos c A B e)).ne'

/-- Between the squeezed ends a global map of heights of positive slope gives the same
pullback. -/
theorem mem_graphMove_stretchExt_iff (c : Fin (l + 1) → ℝ) (A B : CobObj F E d l)
    (G : Set (GraphInf F E 1 l)) {z : GraphInf F E 1 l}
    (h1 : (squeezeObj c A).time (graphParam z) ≤ graphTime z)
    (h2 : graphTime z ≤ (squeezeObj c B).time (graphParam z)) :
    z ∈ graphMove (fun u e => stretchExt (LongCuts.time c e) (margin c A B e) u)
        (fun u e => stretchExtSlope (LongCuts.time c e) (margin c A B e) u) G ↔
      z ∈ graphMove (stretchMap c) (stretchMapSlope c) G := by
  set s := graphParam z
  have hε : margin c A B s.1 ≤ 1 - weight c s * graphTime z ^ 2 := by
    rw [margin, simplexRetraction_self]
    exact inv_le_one_sub_mul_sq (weight_nonneg c s) h1 h2
  refine mem_graphMove_congr (Prod.ext rfl (Prod.ext (funext fun _ => ?_) rfl)) rfl rfl ?_
    fun _ _ => Iff.rfl
  · exact stretchExt_eq (margin_pos c A B s.1) hε
  · exact stretchExtSlope_eq (margin_pos c A B s.1) hε

/-- Between the squeezed ends the squeezed graph is a structured family. -/
theorem isFamily_squeezeGraph (c : Fin (l + 1) → ℝ) (f : A ⟶ B) :
    IsStructuredFamily F E d (timeSlab (squeezeObj c A).time (squeezeObj c B).time)
      (squeezeGraph c f ∩
        {z | z.1.1.2 ∈ timeSlab (squeezeObj c A).time (squeezeObj c B).time}) := by
  set Ω := timeSlab (squeezeObj c A).time (squeezeObj c B).time
  let φ : ℝ → (Fin (l + 1) → ℝ) → ℝ :=
    fun u e => stretchExt (LongCuts.time c e) (margin c A B e) u
  let φ' : ℝ → (Fin (l + 1) → ℝ) → ℝ :=
    fun u e => stretchExtSlope (LongCuts.time c e) (margin c A B e) u
  have hpos : ∀ u e, 0 < φ' u e := fun u e =>
    stretchExtSlope_pos (Real.smoothTransition.nonneg _) (margin_pos c A B e)
  have hφ : IsReparam φ φ' :=
    ⟨contDiff_stretchExt (contDiff_time c) (contDiff_margin c A B) (margin_pos c A B),
      fun u e => hasDerivAt_stretchExt (margin_pos c A B e)⟩
  have hfam : IsStructuredFamily F E d univ (graphMove φ φ' (longGraph f)) :=
    isStructuredFamily_graphMove hφ (fun u e => (hpos u e).le) (fun _ => Iff.rfl)
      (isStructuredFamily_longGraph f) fun p h => absurd h (hpos _ _).ne'
  convert hfam.restrict (isOpen_timeSlab (squeezeObj c A).continuous_time
    (squeezeObj c B).continuous_time) (subset_univ _) using 1
  ext z
  refine and_congr_left fun hz => ?_
  rw [squeezeGraph, mem_inter_iff, and_iff_left ⟨hz.1.le, hz.2.le⟩,
    ← mem_graphMove_stretchExt_iff c A B _ hz.1.le hz.2.le]

omit [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace F E)] in
/-- Near squeezed times a pullback only sees the family near the times. -/
theorem mem_graphMove_stretchMap_congr (c : Fin (l + 1) → ℝ) {G G' : Set (GraphInf F E 1 l)}
    {z : GraphInf F E 1 l} {a b : ℝ} (h1 : squeeze (weight c (graphParam z)) a ≤ graphTime z)
    (h2 : graphTime z ≤ squeeze (weight c (graphParam z)) b)
    (hG : ∀ w : GraphInf F E 1 l, graphParam w = graphParam z →
      graphTime w = stretch (weight c (graphParam z)) (graphTime z) →
      a ≤ graphTime w → graphTime w ≤ b → (w ∈ G ↔ w ∈ G')) :
    z ∈ graphMove (stretchMap c) (stretchMapSlope c) G ↔
      z ∈ graphMove (stretchMap c) (stretchMapSlope c) G' := by
  refine mem_graphMove_congr rfl rfl rfl rfl fun w hw => ?_
  have hp : graphParam w = graphParam z :=
    (congrArg (fun q : (Fin 1 → ℝ) × ExtSimplex l => q.2) hw :)
  have ht : graphTime w = stretch (weight c (graphParam z)) (graphTime z) :=
    congrFun (congrArg Prod.fst hw) 0
  obtain ⟨ha, hb⟩ := stretch_mem_Icc (weight_nonneg c _) h1 h2
  exact hG w hp ht (ha.trans_eq ht.symm) (ht.trans_le hb)

/-- An invariant family is kept by the squeezing. -/
theorem mem_graphMove_cylinder (c : Fin (l + 1) → ℝ) (A : CobObj F E d l)
    (z : GraphInf F E 1 l) :
    z ∈ graphMove (stretchMap c) (stretchMapSlope c) A.cylinder ↔ z ∈ A.cylinder :=
  mem_graphMove_invariant A.isFamily (mem_iff_setTime_mem A.translate_mem)

/-- The squeezed bordism. -/
def squeezeBordism (c : Fin (l + 1) → ℝ) (W : Bordism A B) :
    Bordism (squeezeObj c A) (squeezeObj c B) where
  graph := squeezeGraph c (CobHom.bordism W : A ⟶ B)
  time_lt s := squeeze_strictMono (weight_nonneg c s) (W.time_lt s)
  time_le_graphTime _ hz := hz.2.1
  graphTime_le_time _ hz := hz.2.2
  collar_left := by
    obtain ⟨ε, hεc, hpos, hε⟩ := exists_collar_longGraph_left (CobHom.bordism W : A ⟶ B)
    let η : ExtSimplex l → ℝ := fun s => min (ε s) (B.time s - A.time s)
    have hηpos : ∀ s, 0 < η s := fun s => lt_min (hpos s) (sub_pos.2 (W.time_lt s))
    let top : ExtSimplex l → ℝ := fun s => squeeze (weight c s) (A.time s + η s)
    have htop : Continuous top := by
      have hw : Continuous (weight c) :=
        (contDiff_time c).continuous.comp continuous_subtype_val
      have hh : Continuous fun s => A.time s + η s :=
        A.continuous_time.add (hεc.min (B.continuous_time.sub A.continuous_time))
      exact hh.div (continuous_const.add (hw.mul (hh.pow 2))).sqrt
        fun s => (Real.sqrt_pos.2 (one_add_mul_sq_pos (weight_nonneg c s) _)).ne'
    refine ⟨fun s => top s - (squeezeObj c A).time s,
      htop.sub (squeezeObj c A).continuous_time,
      fun s => sub_pos.2 (squeeze_strictMono (weight_nonneg c s) (by linarith [hηpos s])),
      fun z h₁ h₂ => ?_⟩
    set s := graphParam z
    have hz2 : graphTime z < squeeze (weight c s) (A.time s + η s) := by
      simp only [top] at h₂
      linarith
    have hB : graphTime z ≤ (squeezeObj c B).time s :=
      hz2.le.trans ((squeeze_strictMono (weight_nonneg c s)).monotone
        (by linarith [min_le_right (ε s) (B.time s - A.time s)]))
    refine (and_iff_left ⟨h₁, hB⟩).trans ?_
    refine (mem_graphMove_stretchMap_congr c (a := A.time s) (b := A.time s + η s) h₁ hz2.le
      fun w hp ht _ _ => hε w ?_).trans (mem_graphMove_cylinder c A z)
    have h := squeeze_stretch (one_sub_mul_sq_pos (weight_nonneg c s) h₁ hz2.le)
    rw [hp, ht]
    have : stretch (weight c s) (graphTime z) < A.time s + η s := by
      rw [← (squeeze_strictMono (weight_nonneg c s)).lt_iff_lt, h]
      exact hz2
    linarith [min_le_left (ε s) (B.time s - A.time s)]
  collar_right := by
    obtain ⟨ε, hεc, hpos, hε⟩ := exists_collar_longGraph_right (CobHom.bordism W : A ⟶ B)
    let η : ExtSimplex l → ℝ := fun s => min (ε s) (B.time s - A.time s)
    have hηpos : ∀ s, 0 < η s := fun s => lt_min (hpos s) (sub_pos.2 (W.time_lt s))
    let bot : ExtSimplex l → ℝ := fun s => squeeze (weight c s) (B.time s - η s)
    have hbot : Continuous bot := by
      have hw : Continuous (weight c) :=
        (contDiff_time c).continuous.comp continuous_subtype_val
      have hh : Continuous fun s => B.time s - η s :=
        B.continuous_time.sub (hεc.min (B.continuous_time.sub A.continuous_time))
      exact hh.div (continuous_const.add (hw.mul (hh.pow 2))).sqrt
        fun s => (Real.sqrt_pos.2 (one_add_mul_sq_pos (weight_nonneg c s) _)).ne'
    refine ⟨fun s => (squeezeObj c B).time s - bot s,
      (squeezeObj c B).continuous_time.sub hbot,
      fun s => sub_pos.2 (squeeze_strictMono (weight_nonneg c s) (by linarith [hηpos s])),
      fun z h₁ h₂ => ?_⟩
    set s := graphParam z
    have hz2 : squeeze (weight c s) (B.time s - η s) < graphTime z := by
      simp only [bot] at h₂
      linarith
    have hA : (squeezeObj c A).time s ≤ graphTime z :=
      ((squeeze_strictMono (weight_nonneg c s)).monotone
        (by linarith [min_le_right (ε s) (B.time s - A.time s)])).trans hz2.le
    refine (and_iff_left ⟨hA, h₁⟩).trans ?_
    refine (mem_graphMove_stretchMap_congr c (a := B.time s - η s) (b := B.time s) hz2.le h₁
      fun w hp ht _ _ => hε w ?_).trans (mem_graphMove_cylinder c B z)
    have h := squeeze_stretch (one_sub_mul_sq_pos (weight_nonneg c s) hz2.le h₁)
    rw [hp, ht]
    have : B.time s - η s < stretch (weight c s) (graphTime z) := by
      rw [← (squeeze_strictMono (weight_nonneg c s)).lt_iff_lt, h]
      exact hz2
    linarith [min_le_left (ε s) (B.time s - A.time s)]
  isFamily := isFamily_squeezeGraph c _

/-- The squeezed morphism. -/
def squeezeHom (c : Fin (l + 1) → ℝ) :
    ∀ {A B : CobObj F E d l}, (A ⟶ B) → (squeezeObj c A ⟶ squeezeObj c B)
  | _, _, .id _ => CobHom.id _
  | _, _, .bordism W => CobHom.bordism (squeezeBordism c W)

/-- Squeezing respects composition. -/
theorem squeezeBordism_comp (c : Fin (l + 1) → ℝ) (W : Bordism A B) (W' : Bordism B C) :
    squeezeBordism c (W.comp W') = (squeezeBordism c W).comp (squeezeBordism c W') := by
  refine Bordism.ext (Set.ext fun z => ?_)
  set s := graphParam z
  let fW : A ⟶ B := CobHom.bordism W
  let fW' : B ⟶ C := CobHom.bordism W'
  have hcomp : (CobHom.bordism (W.comp W') : A ⟶ C) = fW ≫ fW' := rfl
  change z ∈ squeezeGraph c (CobHom.bordism (W.comp W') : A ⟶ C) ↔
    z ∈ squeezeGraph c (CobHom.bordism W : A ⟶ B) ∨ z ∈ squeezeGraph c (CobHom.bordism W' : B ⟶ C)
  rw [hcomp]
  have hle : ∀ {a : ℝ}, squeeze (weight c s) a ≤ graphTime z →
      graphTime z ≤ (squeezeObj c B).time s →
      (z ∈ graphMove (stretchMap c) (stretchMapSlope c)
          (longGraph ((CobHom.bordism W : A ⟶ B) ≫ (CobHom.bordism W' : B ⟶ C))) ↔
        z ∈ graphMove (stretchMap c) (stretchMapSlope c)
          (longGraph (CobHom.bordism W : A ⟶ B))) := fun {a} h1 h2 =>
    mem_graphMove_stretchMap_congr c h1 h2 fun w hp _ _ hb =>
      mem_longGraph_comp_of_le _ _ (by rw [hp]; exact hb)
  have hge : ∀ {b : ℝ}, (squeezeObj c B).time s ≤ graphTime z →
      graphTime z ≤ squeeze (weight c s) b →
      (z ∈ graphMove (stretchMap c) (stretchMapSlope c)
          (longGraph ((CobHom.bordism W : A ⟶ B) ≫ (CobHom.bordism W' : B ⟶ C))) ↔
        z ∈ graphMove (stretchMap c) (stretchMapSlope c)
          (longGraph (CobHom.bordism W' : B ⟶ C))) := fun {b} h1 h2 =>
    mem_graphMove_stretchMap_congr c h1 h2 fun w hp _ ha _ =>
      mem_longGraph_comp_of_ge _ _ (by rw [hp]; exact ha)
  constructor
  · rintro ⟨hz, h1, h2⟩
    rcases le_total (graphTime z) ((squeezeObj c B).time s) with h | h
    · exact Or.inl ⟨(hle h1 h).1 hz, h1, h⟩
    · exact Or.inr ⟨(hge h h2).1 hz, h, h2⟩
  · rintro (⟨hz, h1, h2⟩ | ⟨hz, h1, h2⟩)
    · exact ⟨(hle h1 h2).2 hz, h1, h2.trans (squeezeObj_time_le c (W'.time_lt s).le)⟩
    · exact ⟨(hge h1 h2).2 hz, (squeezeObj_time_le c (W.time_lt s).le).trans h1, h2⟩

/-- Squeezing times is a functor. -/
def squeezeFunctor (c : Fin (l + 1) → ℝ) : CobObj F E d l ⥤ CobObj F E d l where
  obj := squeezeObj c
  map f := squeezeHom c f
  map_id _ := rfl
  map_comp f g := by
    cases f with
    | id => rfl
    | bordism W =>
      cases g with
      | id => rfl
      | bordism W' => exact congrArg CobHom.bordism (squeezeBordism_comp c W W')

/-- Squeezing by zero changes no object. -/
theorem squeezeObj_zero (A : CobObj F E d l) : squeezeObj (fun _ => 0) A = A :=
  CobObj.ext (funext fun s => by
    change squeeze (weight (fun _ => 0) s) (A.time s) = A.time s
    rw [weight_zero, squeeze_zero_left]) rfl

/-- Squeezing by zero is the identity. -/
theorem squeezeFunctor_zero :
    squeezeFunctor (F := F) (E := E) (d := d) (l := l) (fun _ => 0) = 𝟭 _ := by
  refine CategoryTheory.Functor.ext squeezeObj_zero fun A B f => CobHom.ext_graph ?_
  refine Eq.trans ?_ (CobHom.graph?_eqToHom (squeezeObj_zero A) (squeezeObj_zero B).symm _).symm
  cases f with
  | id => rfl
  | bordism W =>
    refine congrArg some (Set.ext fun z => ?_)
    have ht : ∀ C : CobObj F E d l, (squeezeObj (fun _ => 0) C).time = C.time := fun C =>
      congrArg CobObj.time (squeezeObj_zero C)
    have hg : graphMove (stretchMap fun _ : Fin (l + 1) => (0 : ℝ))
        (stretchMapSlope fun _ => 0) (longGraph (CobHom.bordism W : A ⟶ B)) =
          longGraph (CobHom.bordism W : A ⟶ B) := by
      refine graphMove_id (isStructuredFamily_longGraph _) (fun u s => ?_) fun u s => ?_
      · exact (congrArg (stretch · u) (weight_zero s)).trans (stretch_zero_left u)
      · exact (congrArg (stretchSlope · u) (weight_zero s)).trans (stretchSlope_zero_left u)
    change z ∈ squeezeGraph (fun _ => 0) (CobHom.bordism W : A ⟶ B) ↔ z ∈ W.graph
    rw [squeezeGraph, hg, ht, ht]
    refine ⟨fun h => (mem_longGraph_bordism W h.2.1 h.2.2).1 h.1, fun h => ?_⟩
    have h1 := W.time_le_graphTime z h
    have h2 := W.graphTime_le_time z h
    exact ⟨(mem_longGraph_bordism W h1 h2).2 h, h1, h2⟩

/-- Squeezing is natural in the simplex, on objects. -/
theorem squeezeObj_pullback (f : Fin (m + 1) → Fin (l + 1)) (c : Fin (l + 1) → ℝ)
    (A : CobObj F E d l) : (squeezeObj c A).pullback f = squeezeObj (c ∘ f) (A.pullback f) :=
  CobObj.ext (funext fun s => congrArg (squeeze · (A.time (ExtSimplex.map f s))) (weight_map f c s))
    rfl

/-- Squeezing is natural in the simplex. -/
theorem squeezeFunctor_pullback (f : Fin (m + 1) → Fin (l + 1)) (c : Fin (l + 1) → ℝ) :
    squeezeFunctor (F := F) (E := E) (d := d) c ⋙ pullbackFunctor f =
      pullbackFunctor f ⋙ squeezeFunctor (c ∘ f) := by
  refine CategoryTheory.Functor.ext (squeezeObj_pullback f c) fun A B g => CobHom.ext_graph ?_
  refine Eq.trans ?_ (CobHom.graph?_eqToHom (squeezeObj_pullback f c A)
    (squeezeObj_pullback f c B).symm _).symm
  cases g with
  | id => rfl
  | bordism W =>
    refine congrArg some ?_
    change GraphInf.map f ⁻¹' squeezeGraph c (CobHom.bordism W : A ⟶ B) =
      squeezeGraph (c ∘ f) (CobHom.bordism (W.pullback f) : A.pullback f ⟶ B.pullback f)
    rw [squeezeGraph, preimage_inter, preimage_graphMove f (ψ := stretchMap (c ∘ f))
      (ψ' := stretchMapSlope (c ∘ f))
      (fun u s => congrArg (stretch · u) (weight_map f c s))
      (fun u s => congrArg (stretchSlope · u) (weight_map f c s)), longGraph_pullback]
    have ht : ∀ (C : CobObj F E d l) s, (squeezeObj c C).time (ExtSimplex.map f s) =
        (squeezeObj (c ∘ f) (C.pullback f)).time s := fun C s =>
      congrFun (congrArg CobObj.time (squeezeObj_pullback f c C)) s
    refine congrArg₂ (· ∩ ·) rfl (Set.ext fun z => ?_)
    change _ ∧ _ ↔ _ ∧ _
    rw [← ht, ← ht]
    rfl

/-- Squeezing keeps positive boundary. -/
theorem isPositive_squeeze (c : Fin (l + 1) → ℝ) {f : A ⟶ B}
    (hf : PositiveBoundary.IsPositive f) :
    PositiveBoundary.IsPositive ((squeezeFunctor c).map f) := by
  cases f with
  | id => trivial
  | bordism W =>
    intro s
    have hτ := weight_nonneg c s
    have hfam := isStructuredFamily_longGraph (CobHom.bordism W : A ⟶ B)
    have hgraph : ∀ p : (ℕ → ℝ) × ℝ,
        p ∈ PositiveBoundary.slice (squeezeBordism c W).graph s ↔
          (squeeze (weight c s) (A.time s) ≤ p.2 ∧ p.2 ≤ squeeze (weight c s) (B.time s)) ∧
            (p.1, stretch (weight c s) p.2) ∈ PositiveBoundary.slice W.graph s := by
      intro p
      have h : p ∈ PositiveBoundary.slice (squeezeBordism c W).graph s ↔
          (squeeze (weight c s) (A.time s) ≤ p.2 ∧ p.2 ≤ squeeze (weight c s) (B.time s)) ∧
            p ∈ PositiveBoundary.slice
              (graphMove (stretchMap c) (stretchMapSlope c) (longGraph (CobHom.bordism W : A ⟶ B)))
              s := by
        simp only [PositiveBoundary.mem_slice_iff]
        constructor
        · rintro ⟨z, ⟨hz, h1, h2⟩, e1, e2, e3⟩
          subst e3
          exact ⟨e2 ▸ ⟨h1, h2⟩, z, hz, e1, e2, rfl⟩
        · rintro ⟨⟨h1, h2⟩, z, hz, e1, e2, rfl⟩
          exact ⟨z, ⟨hz, e2 ▸ h1, e2 ▸ h2⟩, e1, e2, rfl⟩
      rw [h, mem_slice_graphMove hfam]
      refine and_congr_right fun hp => ?_
      obtain ⟨ha, hb⟩ := stretch_mem_Icc hτ hp.1 hp.2
      simp only [PositiveBoundary.mem_slice_iff]
      constructor
      · rintro ⟨w, hw, e1, e2, rfl⟩
        exact ⟨w, (mem_longGraph_bordism W (e2.symm ▸ ha) (e2.symm ▸ hb)).1 hw, e1, e2, rfl⟩
      · rintro ⟨w, hw, e1, e2, rfl⟩
        exact ⟨w, (mem_longGraph_bordism W (e2.symm ▸ ha) (e2.symm ▸ hb)).2 hw, e1, e2, rfl⟩
    have hW : ∀ p ∈ PositiveBoundary.slice W.graph s, p.2 ≤ B.time s := by
      intro p hp
      obtain ⟨z, hz, -, e2, rfl⟩ := PositiveBoundary.mem_slice_iff.1 hp
      exact e2 ▸ W.graphTime_le_time z hz
    refine reaches_of_monotone (h := Prod.snd) (g := fun p => (p.1, squeeze (weight c s) p.2))
      (continuous_fst.prodMk (continuous_snd.div
        (continuous_const.add (continuous_const.mul (continuous_snd.pow 2))).sqrt
        fun p => (Real.sqrt_pos.2 (one_add_mul_sq_pos hτ p.2)).ne'))
      (fun p hp ha => ⟨(hgraph _).2 ⟨⟨(squeeze_strictMono hτ).monotone ha,
        (squeeze_strictMono hτ).monotone (hW p hp)⟩, by rwa [stretch_squeeze hτ]⟩,
        (squeeze_strictMono hτ).monotone ha⟩) ?_
      (fun p _ hb => (squeeze_strictMono hτ).monotone hb) (hf s)
    intro q hq _
    obtain ⟨⟨h1, h2⟩, hmem⟩ := (hgraph q).1 hq
    exact ⟨_, hmem, (stretch_mem_Icc hτ h1 h2).1,
      Prod.ext rfl (squeeze_stretch (one_sub_mul_sq_pos hτ h1 h2))⟩

end StableMappingClass.TimeBounded
