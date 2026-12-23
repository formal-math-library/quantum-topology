import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.PuncturedSphere
import Canon.Other.Proofs.Lemmas.Manifold.PL.DiscBall
import Canon.Other.Proofs.Lemmas.Manifold.PL.Face
import Canon.Other.Proofs.Lemmas.Manifold.PL.PLBall

/-!
# Realised closed surfaces of Euler characteristic two are PL spheres

The top of the cube surface goes onto one triangle and the other five faces, flattened onto the
square, onto the disc formed by the rest.
-/

open Set Geometry
open Canon.TriangleSurface

namespace Canon

/-- A number cut off at distance `s` from zero. -/
def clampAt (s a : ℝ) : ℝ :=
  max (-s) (min s a)

/-- Cutting off is piecewise affine. -/
theorem IsPiecewiseAffineOn.clampAt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {A : Set V} (s a : V →ᴬ[ℝ] ℝ) : IsPiecewiseAffineOn (fun x ↦ clampAt (s x) (a x)) A :=
  ((isPiecewiseAffineOn_continuousAffineMap (-s) A).max
    ((isPiecewiseAffineOn_continuousAffineMap s A).min
      (isPiecewiseAffineOn_continuousAffineMap a A))).congr fun x _ ↦ by simp [Canon.clampAt]

/-- The height of a point of the cube, from zero to one. -/
noncomputable def cubeHeight (x : Fin 3 → ℝ) : ℝ :=
  (x 2 + 1) / 2

/-- The faces of the cube other than the top flattened onto the square: the bottom becomes the
middle ninth and the upper rim stays. -/
noncomputable def flattenCube (x : Fin 3 → ℝ) : Fin 2 → ℝ :=
  fun i ↦ x i.castSucc / 3 + 2 / 3 * clampAt (cubeHeight x) (x i.castSucc)

/-- The surface of the cube without the open top. -/
def cubeCup : Set (Fin 3 → ℝ) :=
  plSphere 2 ∩ {x | x 2 = -1 ∨ ∃ i : Fin 2, |x i.castSucc| = 1}

/-- The top of the cube. -/
def cubeTop : Set (Fin 3 → ℝ) :=
  plSphere 2 ∩ {x | x 2 = 1}

/-- The faces other than the top and the top fill the sphere. -/
theorem cubeTop_union_cubeCup : cubeTop ∪ cubeCup = plSphere 2 := by
  refine subset_antisymm (union_subset inter_subset_left inter_subset_left) fun x hx ↦ ?_
  obtain ⟨i, hi⟩ := hx.2
  fin_cases i
  · exact .inr ⟨hx, .inr ⟨0, hi⟩⟩
  · exact .inr ⟨hx, .inr ⟨1, hi⟩⟩
  · rcases eq_or_eq_neg_of_abs_eq hi with h | h
    exacts [.inl ⟨hx, h⟩, .inr ⟨hx, .inl h⟩]

/-- The top of the cube and the rest of its surface are closed. -/
theorem isClosed_cubeTop_cubeCup : IsClosed cubeTop ∧ IsClosed cubeCup := by
  refine ⟨(isCompact_plSphere 2).isClosed.inter (isClosed_eq (continuous_apply 2) continuous_const),
    (isCompact_plSphere 2).isClosed.inter ?_⟩
  rw [show {x : Fin 3 → ℝ | x 2 = -1 ∨ ∃ i : Fin 2, |x i.castSucc| = 1} =
    {x | x 2 = -1} ∪ ⋃ i : Fin 2, {x | |x i.castSucc| = 1} by ext; simp]
  exact (isClosed_eq (continuous_apply 2) continuous_const).union
    (isClosed_iUnion_of_finite fun i ↦
      isClosed_eq (continuous_apply i.castSucc).abs continuous_const)

/-- Flattening is a piecewise-affine bijection of the cup onto the square and fixes the rim. -/
theorem flattenCube_spec :
    IsPiecewiseAffineBijOn flattenCube cubeCup (plBall 2) ∧
      ∀ x ∈ plBall 3, x 2 = 1 → flattenCube x = fun i ↦ x i.castSucc := by
  let p : Fin 3 → (Fin 3 → ℝ) →ᴬ[ℝ] ℝ := fun j ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j).toContinuousAffineMap
  let h : (Fin 3 → ℝ) →ᴬ[ℝ] ℝ := (1 / 2 : ℝ) • (p 2 + ContinuousAffineMap.const ℝ _ 1)
  have hh : ∀ x, h x = cubeHeight x := fun x ↦ by simp [h, p, cubeHeight]; ring
  have hpa : IsPiecewiseAffineOn flattenCube cubeCup := by
    refine isPiecewiseAffineOn_pi fun i ↦ ?_
    -- one affine map after the pair of the coordinate and its cut
    let a : (Fin 2 → ℝ) →ᴬ[ℝ] ℝ :=
      ((1 / 3 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
        (2 / 3 : ℝ) • ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin 2 ↦ ℝ) 1).toContinuousAffineMap
    have hpair : IsPiecewiseAffineOn (fun x ↦ ![p i.castSucc x, clampAt (h x) (p i.castSucc x)])
        cubeCup := isPiecewiseAffineOn_pi (Fin.forall_fin_two.2
      ⟨(isPiecewiseAffineOn_continuousAffineMap (p i.castSucc) _).congr fun x _ ↦ by simp,
        (IsPiecewiseAffineOn.clampAt h (p i.castSucc)).congr fun x _ ↦ by simp⟩)
    refine ((isPiecewiseAffineOn_continuousAffineMap a univ).comp hpair (mapsTo_univ _ _)).congr
      fun x _ ↦ ?_
    simp only [flattenCube, ← hh, a, Function.comp_apply, p]
    simp
    ring
  have hrim : ∀ x ∈ plBall 3, x 2 = 1 → flattenCube x = fun i ↦ x i.castSucc := by
    intro x hx h2
    funext i
    obtain ⟨h₁, h₂⟩ := abs_le.1 (hx i.castSucc)
    simp only [flattenCube, cubeHeight, h2, clampAt]
    norm_num
    rw [min_eq_right h₂, max_eq_right h₁]
    ring
  -- the height and the coordinates are read from the image
  have hfacts : ∀ x ∈ cubeCup, (∀ i : Fin 2, |flattenCube x i| ≤ 1 / 3 + 2 / 3 * cubeHeight x ∧
      x i.castSucc = 3 * flattenCube x i - 2 * clampAt (cubeHeight x) (flattenCube x i)) ∧
      0 ≤ cubeHeight x ∧ cubeHeight x ≤ 1 ∧
      (cubeHeight x = 0 ∨ ∃ i : Fin 2, |flattenCube x i| = 1 / 3 + 2 / 3 * cubeHeight x) := by
    rintro x ⟨⟨hx, -⟩, hc⟩
    obtain ⟨h₁, h₂⟩ := abs_le.1 (hx 2)
    have hs : 0 ≤ cubeHeight x ∧ cubeHeight x ≤ 1 := by
      constructor <;> simp only [cubeHeight] <;> linarith
    refine ⟨fun i ↦ ?_, hs.1, hs.2, ?_⟩
    · obtain ⟨g₁, g₂⟩ := abs_le.1 (hx i.castSucc)
      simp only [flattenCube, clampAt, abs_le]
      rcases le_total (x i.castSucc) (-cubeHeight x) with h | h <;>
        rcases le_total (cubeHeight x) (x i.castSucc) with h' | h'
      all_goals
        refine ⟨⟨?_, ?_⟩, ?_⟩ <;>
          simp only [max_def, min_def] <;> split_ifs <;> linarith
    · rcases hc with hc | ⟨i, hi⟩
      · left; simp [cubeHeight, hc]
      · right
        refine ⟨i, ?_⟩
        simp only [flattenCube, clampAt]
        rcases eq_or_eq_neg_of_abs_eq hi with h | h <;> rw [h]
        · rw [min_eq_left hs.2, max_eq_right (by linarith), abs_of_nonneg (by linarith)]
        · rw [min_eq_right (by linarith), max_eq_left (by linarith),
            abs_of_nonpos (by linarith)]
          ring
  refine ⟨⟨hpa, fun x hx i ↦ ?_, fun x hx y hy he ↦ ?_, fun v hv ↦ ?_⟩, hrim⟩
  · obtain ⟨h, -, h1, -⟩ := hfacts x hx
    exact (h i).1.trans (by linarith)
  · obtain ⟨hxi, hx0, -, hxs⟩ := hfacts x hx
    obtain ⟨hyi, hy0, -, hys⟩ := hfacts y hy
    have hle : cubeHeight x ≤ cubeHeight y ∧ cubeHeight y ≤ cubeHeight x := by
      refine ⟨?_, ?_⟩
      · rcases hxs with h | ⟨i, hi⟩
        · linarith
        · have := (hyi i).1; rw [← he, hi] at this; linarith
      · rcases hys with h | ⟨i, hi⟩
        · linarith
        · have := (hxi i).1; rw [he, hi] at this; linarith
    have hh' := le_antisymm hle.1 hle.2
    funext j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · show x 2 = y 2
      simp only [cubeHeight] at hh'
      linarith
    · rw [(hxi i).2, (hyi i).2, he, hh']
  · set m := max |v 0| |v 1|
    set s := max 0 ((3 * m - 1) / 2)
    have hm : ∀ i, |v i| ≤ m := Fin.forall_fin_two.2 ⟨le_max_left _ _, le_max_right _ _⟩
    have hs0 : 0 ≤ s := le_max_left _ _
    have hs1 : s ≤ 1 := max_le zero_le_one (by
      have : m ≤ 1 := max_le (hv 0) (hv 1)
      linarith)
    have hms : m ≤ 1 / 3 + 2 / 3 * s := by
      have := le_max_right 0 ((3 * m - 1) / 2)
      linarith
    let x : Fin 3 → ℝ := Fin.snoc (fun i ↦ 3 * v i - 2 * clampAt s (v i)) (2 * s - 1)
    have hx2 : x 2 = 2 * s - 1 := Fin.snoc_last _ _
    have hxi : ∀ i : Fin 2, x i.castSucc = 3 * v i - 2 * clampAt s (v i) := fun i ↦
      Fin.snoc_castSucc _ _ _
    have hball : x ∈ plBall 3 := by
      intro j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · show |x 2| ≤ 1
        rw [hx2, abs_le]; constructor <;> linarith
      · obtain ⟨g₁, g₂⟩ := abs_le.1 ((hm i).trans hms)
        rw [hxi, abs_le]
        simp only [clampAt, max_def, min_def]
        constructor <;> split_ifs <;> linarith
    have hside : x 2 = -1 ∨ ∃ i : Fin 2, |x i.castSucc| = 1 := by
      rcases le_total ((3 * m - 1) / 2) 0 with h | h
      · left; rw [hx2, show s = 0 from max_eq_left h]; ring
      · right
        have hsm : s = (3 * m - 1) / 2 := max_eq_right h
        obtain ⟨i, hi⟩ : ∃ i, |v i| = m := by
          rcases max_choice |v 0| |v 1| with h | h
          exacts [⟨0, h.symm⟩, ⟨1, h.symm⟩]
        refine ⟨i, ?_⟩
        rw [hxi]
        simp only [clampAt]
        rcases abs_choice (v i) with hc | hc <;> rw [hc] at hi
        · rw [min_eq_left (by linarith), max_eq_right (by linarith), abs_of_nonneg (by linarith)]
          linarith
        · rw [min_eq_right (by linarith), max_eq_left (by linarith), abs_of_nonpos (by linarith)]
          linarith
    refine ⟨x, ⟨⟨hball, ?_⟩, hside⟩, funext fun i ↦ ?_⟩
    · rcases hside with h | ⟨i, hi⟩
      exacts [⟨2, by rw [h]; norm_num⟩, ⟨_, hi⟩]
    · have hs : cubeHeight x = s := by simp only [cubeHeight, hx2]; ring
      simp only [flattenCube, hs, hxi, clampAt, max_def, min_def]
      split_ifs <;> linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]

/-- A realised closed connected surface of Euler characteristic two is a piecewise-affine sphere. -/
theorem exists_bijOn_plSphere_of_eulerChar {K : SimplicialComplex ℝ E} {T : Finset (Finset E)}
    (hTK : ∀ t ∈ T, t ∈ K.faces) (hS : IsSurface T) (hS0 : boundary T = ∅)
    (hconn : TriangleSurface.IsConnected T) (hχ : eulerChar T = 2) :
    ∃ j, IsPiecewiseAffineBijOn j (plSphere 2) (⋃ t ∈ T, convexHull ℝ (t : Set E)) := by
  classical
  obtain ⟨t₀, ht₀⟩ := hconn.1
  obtain ⟨hD, hDb⟩ := hS.isDisc_erase hconn hS0 hχ ht₀
  obtain ⟨hO, hOb⟩ := isDisc_singleton (hS.card_eq t₀ ht₀)
  obtain ⟨S, v, hlD⟩ := hD.exists_labelledRim
  have hlO : IsLabelledRim {t₀} S v :=
    ⟨hlD.three_le, hlD.injOn, fun e ↦ by rw [hOb, ← hDb]; exact hlD.boundary_iff e⟩
  have hind : ∀ t ∈ T, AffineIndependent ℝ fun x : t ↦ id (x : E) := fun t ht ↦ K.indep (hTK t ht)
  have hint : ∀ s ∈ T, ∀ t ∈ T, convexHull ℝ (id '' (s : Set E)) ∩ convexHull ℝ
    (id '' (t : Set E)) ⊆
      convexHull ℝ (id '' ↑(s ∩ t)) := fun s hs t ht ↦ by
    simpa using K.inter_subset_convexHull (hTK s hs) (hTK t ht)
  have hsubD : ∀ t ∈ T.erase t₀, t ∈ T := fun t ↦ Finset.mem_of_mem_erase
  have hsubO : ∀ t ∈ ({t₀} : Finset (Finset E)), t ∈ T := by simpa using ht₀
  obtain ⟨φ, hφ, hφs⟩ := exists_bijOn_modelPolygon hD hlD (fun t ht ↦ hind t (hsubD t ht))
    fun s hs t ht ↦ hint s (hsubD s hs) t (hsubD t ht)
  obtain ⟨χ, hχ', hχs⟩ := exists_bijOn_modelPolygon hO hlO (fun t ht ↦ hind t (hsubO t ht))
    fun s hs t ht ↦ hint s (hsubO s hs) t (hsubO t ht)
  obtain ⟨ψ, hψ, hψr⟩ := exists_bijOn_square_modelPolygon hlD.three_le
  simp only [id_eq, image_id'] at hφ hχ'
  have hrimeq : EqOn χ φ (modelRim S) := by
    rintro z ⟨a, b, hab, hz⟩
    rw [segment_eq_image_lineMap] at hz
    obtain ⟨θ, hθ, rfl⟩ := hz
    rw [hχs a b hab θ hθ, hφs a b hab θ hθ]
  let π : (Fin 3 → ℝ) →ᴬ[ℝ] (Fin 2 → ℝ) :=
    (ContinuousLinearMap.pi fun i : Fin 2 ↦
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i.castSucc).toContinuousAffineMap
  have hπ : ∀ x i, π x i = x i.castSucc := fun x i ↦ rfl
  have hlift : ∀ w ∈ plBall 2, (Fin.snoc w 1 : Fin 3 → ℝ) ∈ cubeTop ∧ π (Fin.snoc w 1) = w := by
    intro w hw
    refine ⟨⟨⟨fun j ↦ ?_, 2, ?_⟩, Fin.snoc_last _ _⟩,
      funext fun i ↦ (hπ _ i).trans (Fin.snoc_castSucc ..)⟩
    · refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · rw [Fin.snoc_last, abs_one]
      · rw [Fin.snoc_castSucc]; exact hw i
    · show |(Fin.snoc w 1 : Fin 3 → ℝ) (Fin.last 2)| = 1
      rw [Fin.snoc_last, abs_one]
  have htop : IsPiecewiseAffineBijOn π cubeTop (plBall 2) := by
    refine .of_affine π ⟨fun x hx i ↦ hx.1.1 _, fun x hx y hy he ↦ funext fun j ↦ ?_,
      fun w hw ↦ ⟨_, hlift w hw⟩⟩
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    exacts [hx.2.trans hy.2.symm, congrFun he i]
  obtain ⟨hflat, hflat1⟩ := flattenCube_spec
  have hcommon : ∀ x ∈ cubeTop ∩ cubeCup,
      flattenCube x = π x ∧ ψ (π x) ∈ modelRim S := by
    rintro x ⟨⟨hx, h2⟩, -, hc⟩
    refine ⟨hflat1 x hx.1 h2, hψr.subset (mem_image_of_mem ψ ⟨fun i ↦ hx.1 _, ?_⟩)⟩
    rcases hc with hc | ⟨i, hi⟩
    · exfalso; simp only [mem_ofPred_eq] at h2; linarith
    · exact ⟨i, hi⟩
  obtain ⟨k, hk, -, -⟩ := IsPiecewiseAffineBijOn.exists_union isClosed_cubeTop_cubeCup.1
    isClosed_cubeTop_cubeCup.2 (hχ'.comp (hψ.comp htop)) (hφ.comp (hψ.comp hflat))
    (fun x hx ↦ by
      obtain ⟨h1, h2⟩ := hcommon x hx
      show χ (ψ (π x)) = φ (ψ (flattenCube x))
      rw [h1]; exact hrimeq h2)
    (by
      rintro y ⟨hy₀, hy⟩
      obtain ⟨t, ht, hyt⟩ := mem_iUnion₂.1 hy
      simp only [Finset.mem_singleton, iUnion_iUnion_eq_left] at hy₀
      obtain ⟨htne, htT⟩ := Finset.mem_erase.1 ht
      have hys : y ∈ convexHull ℝ (↑(t₀ ∩ t) : Set E) := by
        simpa using hint t₀ ht₀ t htT ⟨by simpa using hy₀, by simpa using hyt⟩
      have hlt : (t₀ ∩ t).card < 3 := by
        rw [← hS.card_eq t₀ ht₀]
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
          ⟨Finset.inter_subset_left, fun h ↦ htne ?_⟩)
        exact (Finset.eq_of_subset_of_card_le (Finset.inter_eq_left.1 h)
          (by rw [hS.card_eq t htT, hS.card_eq t₀ ht₀])).symm
      obtain ⟨e, hse, het, hec⟩ := Finset.exists_subsuperset_card_eq
        (Finset.inter_subset_left (s₂ := t)) (Nat.lt_succ_iff.1 hlt)
        (by rw [hS.card_eq t₀ ht₀]; norm_num)
      obtain ⟨a, b, hab, rfl⟩ := (hlO.boundary_iff e).1
        (by rw [hOb]; exact Finset.mem_powersetCard.2 ⟨het, hec⟩)
      have hy' := convexHull_mono (Finset.coe_subset.2 hse) hys
      rw [Finset.coe_pair, convexHull_pair] at hy'
      obtain ⟨z, hz, rfl⟩ : y ∈ χ '' segment ℝ (parabolaVertex a) (parabolaVertex b) := by
        rw [image_segment_of_lineMap (hχs a b hab)]; exact hy'
      obtain ⟨w, hw, rfl⟩ := hψr.superset (⟨a, b, hab, hz⟩ : z ∈ modelRim S)
      obtain ⟨htopw, hπw⟩ := hlift w hw.1
      obtain ⟨i, hi⟩ := hw.2
      refine ⟨_, ⟨htopw, htopw.1, .inr ⟨i, by rw [Fin.snoc_castSucc]; exact hi⟩⟩, ?_⟩
      show χ (ψ (π (Fin.snoc w 1))) = χ (ψ w)
      rw [hπw])
  refine ⟨k, ?_⟩
  rw [cubeTop_union_cubeCup] at hk
  convert hk using 1
  rw [← Finset.insert_erase ht₀]
  simp

end Canon
