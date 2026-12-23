import Canon.CobordismSingularities.Structured.Datum
import Canon.Lemmas.Bordism.Higher.FramedPoint
import Canon.Lemmas.CobordismSingularities.Structured.LengthZero
import Canon.Lemmas.CobordismSingularities.Structured.SimpleData
import Canon.Topology.Models.MobiusBundle

/-!
# A point as link over a twisted bundle

In dimension two the singular labels form the circle with the Möbius line bundle, the regular
labels the circle with the sum of a trivial line and the Möbius line, and over every label the
link is one point, whose value is the radial component followed by the vector of the line.

## Main definitions

* `CobordismSingularities.TwistedPoint.datum`: this datum.
-/

namespace CobordismSingularities.TwistedPoint

open CategoryTheory Simplicial Opposite Bundle HigherBord HigherCat

open scoped ContDiff

/-- The linear map of the plane that multiplies the second coordinate by `s`. -/
noncomputable def reflect (s : ℝ) : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.proj (0 : Fin 2)).smulRight (EuclideanSpace.single 0 1) +
    s • (EuclideanSpace.proj (1 : Fin 2)).smulRight (EuclideanSpace.single 1 1)

/-- The two coordinates of a reflected vector. -/
theorem reflect_apply (s : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    reflect s w 0 = w 0 ∧ reflect s w 1 = s * w 1 := by
  constructor <;> simp [reflect]

/-- Multiplying by `1` changes nothing. -/
theorem reflect_one_apply (w : EuclideanSpace ℝ (Fin 2)) : reflect 1 w = w := by
  refine PiLp.ext fun p => ?_
  fin_cases p
  · exact (reflect_apply 1 w).1
  · exact (reflect_apply 1 w).2.trans (one_mul _)

/-- The sign between two charts of the Möbius bundle at a point. -/
noncomputable def changeSign (i j : Bool) (z : Circle) : ℝ := if i = j then 1 else Mobius.sign z

/-- Reflections compose by multiplying the signs. -/
theorem reflect_reflect (s t : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    reflect s (reflect t w) = reflect (s * t) w := by
  refine PiLp.ext fun p => ?_
  fin_cases p
  · exact (reflect_apply s _).1.trans ((reflect_apply t w).1.trans (reflect_apply _ w).1.symm)
  · exact (reflect_apply s _).2.trans ((congrArg (s * ·) (reflect_apply t w).2).trans
      ((mul_assoc s t (w 1)).symm.trans (reflect_apply _ w).2.symm))

/-- A reflection depends continuously on its sign. -/
theorem continuous_reflect : Continuous reflect :=
  continuous_const.add (continuous_id.smul continuous_const)

/-- The signs between three charts multiply. -/
theorem changeSign_mul (i j k : Bool) (z : Circle) :
    changeSign j k z * changeSign i j z = changeSign i k z := by
  cases i <;> cases j <;> cases k <;> simp [changeSign, Mobius.sign_mul_sign]

/-- The sign between two charts is continuous where both are defined. -/
theorem continuousOn_changeSign (i j : Bool) :
    ContinuousOn (changeSign i j) (Mobius.core.baseSet i ∩ Mobius.core.baseSet j) := by
  unfold changeSign
  by_cases hij : i = j
  · simp only [hij, if_true]
    exact continuousOn_const
  · simp only [hij, if_false]
    refine Mobius.continuousOn_sign.mono ?_
    rintro z ⟨hi, hj⟩
    cases i <;> cases j
    · exact absurd rfl hij
    · exact ⟨hi, hj⟩
    · exact ⟨hj, hi⟩
    · exact absurd rfl hij

/-- The plane bundle, the sum of a trivial line and the Möbius line, by the charts of the latter. -/
noncomputable def core : VectorBundleCore ℝ Circle (EuclideanSpace ℝ (Fin 2)) Bool where
  baseSet := Mobius.core.baseSet
  isOpen_baseSet := Mobius.core.isOpen_baseSet
  indexAt := Mobius.core.indexAt
  mem_baseSet_at := Mobius.core.mem_baseSet_at
  coordChange i j z := reflect (changeSign i j z)
  coordChange_self _ _ _ v :=
    (congrArg (fun s => reflect s v) (if_pos rfl)).trans (reflect_one_apply v)
  continuousOn_coordChange i j :=
    continuous_reflect.comp_continuousOn (continuousOn_changeSign i j)
  coordChange_comp i j k x _ v :=
    (reflect_reflect _ _ v).trans (congrArg (fun s => reflect s v) (changeSign_mul i j k x))

/-- The fibres of the plane bundle. -/
abbrev Plane (z : Circle) : Type := core.Fiber z

/-- The fibres of the plane bundle carry the norm of the plane. -/
noncomputable instance instNormedAddCommGroup (z : Circle) : NormedAddCommGroup (Plane z) :=
  inferInstanceAs (NormedAddCommGroup (EuclideanSpace ℝ (Fin 2)))

/-- The fibres of the plane bundle carry the inner product of the plane. -/
noncomputable instance instInnerProductSpace (z : Circle) : InnerProductSpace ℝ (Plane z) :=
  inferInstanceAs (InnerProductSpace ℝ (EuclideanSpace ℝ (Fin 2)))

/-- The inner products vary continuously, as the changes of charts preserve them. -/
instance isContinuousRiemannianBundle :
    IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) Plane := by
  refine ⟨fun x ↦ innerSL ℝ, ?_, fun x v w ↦ rfl⟩
  rw [continuous_iff_continuousAt]
  intro x
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨continuousAt_id, ?_⟩
  have hopen : (trivializationAt (EuclideanSpace ℝ (Fin 2)) Plane x).baseSet ∈ nhds x :=
    (trivializationAt (EuclideanSpace ℝ (Fin 2)) Plane x).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt' x)
  refine (continuousAt_const (y := innerSL ℝ)).congr ?_
  filter_upwards [hopen] with y hy
  ext v w
  simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
    ContinuousLinearMap.comp_apply]
  have hy1 : y ∈ (trivializationAt (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
      (fun x => Plane x →L[ℝ] ℝ) x).baseSet := by
    rw [hom_trivializationAt_baseSet]
    exact ⟨hy, Set.mem_univ y⟩
  rw [core.trivializationAt_symmL hy,
    Trivialization.continuousLinearMapAt_apply, Trivialization.linearMapAt_apply, if_pos hy1,
    hom_trivializationAt_apply]
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply]
  have hy' : y ∈ (trivializationAt ℝ (Bundle.Trivial Circle ℝ) x).baseSet := Set.mem_univ y
  rw [core.trivializationAt_symmL hy,
    Trivialization.continuousLinearMapAt_apply, Trivialization.linearMapAt_apply, if_pos hy']
  show inner ℝ v w = inner ℝ (reflect (changeSign _ _ y) v) (reflect (changeSign _ _ y) w)
  set s := changeSign (core.indexAt x) (core.indexAt y) y with hs
  have hss : s * s = 1 := by
    rw [hs, changeSign]
    split_ifs <;> simp [Mobius.sign_mul_sign]
  simp only [PiLp.inner_apply, Fin.sum_univ_two, reflect_apply, RCLike.inner_apply, conj_trivial]
  linear_combination (-(w 1 * v 1)) * hss

/-- The radial component followed by the coordinate of a vector of the Möbius line. -/
noncomputable def value (b : ℝ) (v : TotalSpace (EuclideanSpace ℝ (Fin 1)) MobiusLine) :
    TotalSpace (EuclideanSpace ℝ (Fin 2)) Plane :=
  ⟨v.proj, (WithLp.toLp 2 ![b, Mobius.coord v.2] : EuclideanSpace ℝ (Fin 2))⟩

/-- The plane bundle over the circle and the Möbius line, with one point as link over every
label. -/
noncomputable def shape : StructuredShape 2 1 :=
  ⟨fun j => match j with
    | ⟨0, _⟩ => ({ Base := Circle, Fiber := Plane } : StratumBundle 2)
    | ⟨1, _⟩ => ({ Base := Circle, Fiber := MobiusLine } : StratumBundle 1),
    fun i j => match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => {q | q.1.1 = 0 ∧ q.2 = value q.1.2.1 q.1.2.2},
    fun i i' => match i, i' with | ⟨0, _⟩, ⟨_, h⟩ => absurd h (Nat.not_lt_zero _)⟩

/-- Over every label the link is at the origin, at rest. -/
theorem linkVectors_shape (x : (shape.bundle (Fin.succ 0)).Base) (q : PointVector) :
    (x, q) ∈ shape.linkVectors 0 0 ↔ q = 0 := by
  constructor
  · rintro ⟨z, ⟨h1, -⟩, he⟩
    exact (congrArg Prod.snd he).symm.trans h1
  · rintro rfl
    let v : (shape.bundle (Fin.succ 0)).Total := ⟨x, 0⟩
    exact ⟨(((0 : PointVector), ((0 : ℝ), v)), value 0 v), ⟨rfl, rfl⟩, rfl⟩

/-- The coordinates of a box, the second read through a frame of the Möbius line. -/
noncomputable def boxValue (x : Circle) (c : ℝ) (hc : c * c = 1) :
    (Fin 2 → ℝ) ≃ₗ[ℝ] Plane x where
  toFun u := (WithLp.toLp 2 ![u 0, c * u 1] : EuclideanSpace ℝ (Fin 2))
  map_add' u v := by
    refine PiLp.ext fun p => ?_
    fin_cases p
    · rfl
    · exact mul_add c (u 1) (v 1)
  map_smul' a u := by
    refine PiLp.ext fun p => ?_
    fin_cases p
    · rfl
    · exact mul_left_comm c a (u 1)
  invFun w := ![(show EuclideanSpace ℝ (Fin 2) from w) 0,
    c * (show EuclideanSpace ℝ (Fin 2) from w) 1]
  left_inv u := by
    funext p
    fin_cases p
    · rfl
    · exact (mul_assoc c c (u 1)).symm.trans ((congrArg (· * u 1) hc).trans (one_mul _))
  right_inv w := by
    refine PiLp.ext (p := 2) fun p => ?_
    fin_cases p
    · rfl
    · exact (mul_assoc c c _).symm.trans ((congrArg (· * _) hc).trans (one_mul _))

/-- Read through any frame the point is a fibre. -/
theorem isLinkFibre_shape
    (α : OrthonormalFrameB (2 - (((0 : Fin 1) : ℕ) + 1)) (shape.bundle (Fin.succ 0)).Fiber) :
    shape.IsLinkFibre 0 α := by
  let x : Circle := α.proj
  let b₀ : OrthonormalBasis (Fin 1) ℝ (MobiusLine x) := α.basis
  let c := Mobius.coord (b₀ 0)
  have hc : c * c = 1 := Mobius.apply_zero_mul_self_of_norm_eq_one _ (b₀.orthonormal.1 0)
  have hv : ∀ v : EuclideanSpace ℝ (Fin 1), Mobius.coord (b₀.repr.symm v) = c * v 0 := fun v => by
    rw [← OrthonormalBasis.sum_repr_symm, Fin.sum_univ_one]
    exact (map_smul (EuclideanSpace.proj (0 : Fin 1)) _ _).trans (mul_comm _ _)
  let τ : StrSimplex (EuclideanSpace ℝ (Fin 2)) Plane 0 2 2
      (fun d => (morphismIndex 2 0 d).len) 0 :=
    StrSimplex.box (linkIntervals 2 0) x (boxValue x c hc)
  refine (StructuredShape.isStratified_zero_iff _ _ _ _).2 ?_
  have h : IsBundleStratum (j := 0) 0 (linkIntervals 2 0) fun _ : Fin 1 => τ.graphInf :=
    (isBundleStratum_zero_iff (j := 0) _ _).2 ⟨⟨0, fun _ => ⟨τ, rfl, rfl⟩⟩,
      Subsingleton.pairwise⟩
  have hval : ∀ (b : ℝ) (v : EuclideanSpace ℝ (Fin 1)), value b ⟨x, b₀.repr.symm v⟩ =
      ⟨x, boxValue x c hc (linkDirection 2 0 b v)⟩ := fun b v => by
    refine congrArg (TotalSpace.mk x) (PiLp.ext (p := 2) fun p => ?_)
    fin_cases p
    · show b = linkDirection 2 0 b v 0
      simp [linkDirection]
    · show Mobius.coord (b₀.repr.symm v) = c * linkDirection 2 0 b v 1
      rw [hv]
      simp [linkDirection]
  have e : τ.graphInf = shape.frameCylinder 0 α 0 := by
    ext z
    refine (StrSimplex.mem_graphInf_box _ _ _ z).trans ⟨?_, ?_⟩
    · rintro ⟨h1, h2, h3, h4⟩
      have hu : z.1.2.2 = linkDirection 2 0 (z.1.2.2 0) (WithLp.toLp 2 fun _ => z.1.2.2 1) := by
        funext d
        fin_cases d <;> simp [linkDirection]
      refine ⟨h2, fun d hd => absurd hd (Nat.not_lt_zero _), _, _, hu, Prod.ext h1 h3,
        h4.trans ?_⟩
      exact ((congrArg (fun u => (⟨x, boxValue x c hc u⟩ : TotalSpace _ Plane)) hu).trans
        (hval _ _).symm)
    · rintro ⟨h2, -, b, v, hu, h1, h4⟩
      refine ⟨congrArg Prod.fst h1, h2, congrArg Prod.snd h1, h4.trans ((hval b v).trans ?_)⟩
      exact congrArg (fun u => (⟨x, boxValue x c hc u⟩ : TotalSpace _ Plane)) hu.symm
  exact e ▸ h

/-- The value is continuous in the radial component and the vector. -/
theorem continuous_value :
    Continuous fun p : ℝ × TotalSpace (EuclideanSpace ℝ (Fin 1)) MobiusLine => value p.1 p.2 := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨((FiberBundle.continuous_proj _ _).comp continuous_snd).continuousAt, ?_⟩
  let i := Mobius.core.indexAt p.2.proj
  have hco : ContinuousAt
      (fun q : ℝ × TotalSpace (EuclideanSpace ℝ (Fin 1)) MobiusLine =>
        (Mobius.core.localTriv i q.2).2 0) p :=
    (EuclideanSpace.proj (0 : Fin 1)).continuous.continuousAt.comp
      (continuousAt_snd.comp (((Mobius.core.localTriv i).continuousAt
        ((Mobius.core.mem_localTriv_source i _).2 (Mobius.core.mem_baseSet_at _))).comp
          continuousAt_snd))
  have hpair := (PiLp.continuous_toLp 2 _).continuousAt.comp
    (continuousAt_pi.2 (fun d : Fin 2 => (show ContinuousAt (fun q : ℝ × _ =>
      (![q.1, (Mobius.core.localTriv i q.2).2 0] : Fin 2 → ℝ) d) p by
        fin_cases d
        · exact continuousAt_fst
        · exact hco)))
  refine hpair.congr (Filter.Eventually.of_forall fun q => ?_)
  show _ = reflect (changeSign (Mobius.core.indexAt q.2.proj) i q.2.proj)
    (WithLp.toLp 2 ![q.1, Mobius.coord q.2.2])
  refine PiLp.ext fun d => ?_
  fin_cases d
  · simp [reflect_apply]
  · refine (Mobius.localTriv_apply_zero i q.2).trans ?_
    exact (reflect_apply (changeSign (Mobius.core.indexAt q.2.proj) i q.2.proj)
      (WithLp.toLp 2 ![q.1, Mobius.coord q.2.2])).2.symm

/-- The points form a bundle of links. -/
theorem isLinkBundle_shape : shape.IsLinkBundle 0 := by
  refine ⟨fun j => ?_, fun i' => i'.elim0, fun i' => i'.elim0,
    fun x₀ => ⟨Set.univ, 0, 1, isOpen_univ, trivial, one_pos, fun j => ?_, fun α _ =>
      ⟨fun i' => i'.elim0, fun i' => i'.elim0⟩⟩⟩
  · obtain rfl : j = 0 := Fin.fin_one_eq_zero j
    refine ⟨fun q => value q.1.2.1 q.1.2.2, ?_, ?_⟩
    · exact continuous_value.comp (continuous_snd.comp continuous_subtype_val)
    · ext z
      constructor
      · intro hz
        exact ⟨⟨z.1, z, hz, rfl⟩, Prod.ext rfl hz.2.symm⟩
      · rintro ⟨⟨q, w, hw, rfl⟩, rfl⟩
        exact ⟨hw.1, rfl⟩
  · obtain rfl : j = 0 := Fin.fin_one_eq_zero j
    have h0 : (0 : ℕ → ℝ) = extendZero 0 (0 : Fin 0 → ℝ) := funext fun i => by simp [extendZero]
    refine ⟨fun _ => (0 : PointVector), fun _ => (0 : PointVector), continuousOn_const,
      continuousOn_const, fun x _ => ⟨fun q hq => ?_, fun q hq => ?_⟩, fun _ _ => 0,
      SimpleData.isSmoothFamily_origin _ 0 0, fun x _ q hq => ⟨0, 0, ?_, ?_⟩⟩
    · exact ⟨(linkVectors_shape x _).2 rfl, ((linkVectors_shape _ q).1 hq).symm⟩
    · exact ⟨(linkVectors_shape _ _).2 rfl, ((linkVectors_shape x q).1 hq).symm⟩
    · exact ((linkVectors_shape _ q).1 hq).trans (Prod.ext h0 h0)
    · exact Prod.ext h0 (h0.trans (by simp))

/-- A point as link over the Möbius line. -/
noncomputable def datum : StructuredSingularityDatum 2 1 where
  length_le := Nat.le_succ 1
  bundle := shape.1
  link := shape.2.1
  linkWall := shape.2.2
  isLink i α := by
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    exact isLinkFibre_shape α
  isLinkBundle i := by
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    exact isLinkBundle_shape

end CobordismSingularities.TwistedPoint
