import Canon.Lemmas.StableMappingClass.RationalLoop.StrictUnit
import Canon.Lemmas.StableMappingClass.SpectrumSpheres.BasedSphere
import Canon.Lemmas.StableMappingClass.SpectrumSpheres.Proofs.StableClass

/-!
# The spheres of families of loops

A simplex of loops with frontier at the constant loop is a based simplex of the component of the
constant loop, and every based simplex is one.  Its multiples are families with the multiple of the
class, and it bounds when the class vanishes.

## Main definitions

* `StableMappingClass.familySimplex`: the based simplex of a family.

## Main results

* `StableMappingClass.exists_familySimplex_eq`: every based simplex is one.
* `StableMappingClass.exists_filler_power`: a torsion class gives a null multiple.
-/

noncomputable section

namespace StableMappingClass

open CategoryTheory Limits Opposite Canon CobordismProgram Set StableMappingClass.RationalLoop
open scoped unitInterval Topology Topology.Homotopy

variable {E : SequentialSpectrum.{0}} {q r n : ℕ}

/-- The component of the constant loop. -/
abbrev baseComponent (E : SequentialSpectrum.{0}) : SSet.{0} :=
  (vertexComponent (infiniteLoop.obj E) (baseVertex E) : SSet.{0})

/-- A null homotopy of a family of loops, coned to a family one dimension up. -/
theorem exists_cone_family {τ : SingularSimplex (loopStage E r) (n + 1)}
    (hτ : ∀ t ∈ simplexFrontier (n + 1), τ t = GenLoop.const)
    (h : GenLoop.Homotopic (adjointLoop hτ) GenLoop.const) :
    ∃ u : SingularSimplex (loopStage E r) (n + 2),
      (∀ t, u (facetInclusion 0 t) = τ t) ∧
        ∀ (i : Fin (n + 2)) t, u (facetInclusion i.succ t) = GenLoop.const := by
  obtain ⟨H⟩ := h
  let join : C((Fin (n + 1) → I) × (Fin r → I), Fin (n + 1 + r) → I) :=
    ⟨fun p i => if hi : (i : ℕ) < r then p.2 ⟨i, hi⟩ else p.1 ⟨i - r, by omega⟩,
      continuous_pi fun i => by split_ifs <;> fun_prop⟩
  have hlow : ∀ c v, (fun i => join (c, v) (lowIndex (n + 1) r i)) = c :=
      fun c v => funext fun i => by
    have hi : ¬(lowIndex (n + 1) r i : ℕ) < r := not_lt.2 (Nat.le_add_right _ _)
    simp only [join, ContinuousMap.coe_mk, dif_neg hi]
    exact congrArg c (Fin.ext (Nat.add_sub_cancel_left _ _))
  have hhigh : ∀ c v, (fun i => join (c, v) (highIndex (n + 1) r i)) = v := fun c v =>
    funext fun i => by simp [join, highIndex]
  have hbd : ∀ (s : I) c v, (c ∈ Cube.boundary (Fin (n + 1)) ∨ v ∈ Cube.boundary (Fin r)) →
      H (s, join (c, v)) = E.base r := fun s c v hcv => by
    have hm : join (c, v) ∈ Cube.boundary (Fin (n + 1 + r)) := by
      rcases hcv with ⟨i, hi⟩ | ⟨i, hi⟩
      · exact ⟨lowIndex (n + 1) r i, by rwa [congrFun (hlow c v) i]⟩
      · exact ⟨highIndex (n + 1) r i, by rwa [congrFun (hhigh c v) i]⟩
    exact (H.eq_fst s hm).trans ((adjointLoop hτ).2 _ hm)
  let G : C(ClosedSimplex (n + 1) × I, loopStage E r) :=
    ⟨fun p => ⟨(H.toContinuousMap.comp ((ContinuousMap.const _ p.2).prodMk (join.comp
        ((ContinuousMap.const _ (simplexUnitCube (n + 1) p.1)).prodMk (ContinuousMap.id _))))),
      fun v hv => hbd _ _ _ (.inr hv)⟩,
      (ContinuousMap.continuous_of_continuous_uncurry _ (by
        exact (map_continuous H).comp
          ((continuous_snd.comp continuous_fst).prodMk ((map_continuous join).comp
            (((simplexUnitCube (n + 1)).continuous.comp (continuous_fst.comp continuous_fst)).prodMk
              continuous_snd))))).subtype_mk _⟩
  have hG0 : ∀ t, G (t, 0) = τ t := fun t => GenLoop.ext _ _ fun v => by
    show H (0, join (simplexUnitCube (n + 1) t, v)) = τ t v
    rw [H.apply_zero]
    show simplexLoop hτ _ _ = _
    rw [hlow, hhigh]
    exact congrArg (fun a => τ a v) ((simplexUnitCube (n + 1)).symm_apply_apply t)
  have hG1 : ∀ t, G (t, 1) = GenLoop.const := fun t => GenLoop.ext _ _ fun v => H.apply_one _
  have hGf : ∀ t ∈ simplexFrontier (n + 1), ∀ s, G (t, s) = GenLoop.const := fun t ht s =>
    GenLoop.ext _ _ fun v => hbd _ _ _ (.inl (simplexUnitCube_mem_boundary_iff.2 ht))
  -- the height of a point is twice the first weight, and its foot is read off the other weights
  let cut : ClosedSimplex (n + 2) → ℝ := fun p => min (p 0) (1 / 2)
  have hcut : ∀ p, (0 : ℝ) < 1 - cut p := fun p => by
    have := min_le_right (p 0) (1 / 2 : ℝ)
    simp only [cut]
    linarith
  let foot : ClosedSimplex (n + 2) → Fin (n + 2) → ℝ := fun p i =>
    (p i.succ + if i = 0 then p 0 - cut p else 0) / (1 - cut p)
  have hfoot : ∀ p, foot p ∈ stdSimplex ℝ (Fin (n + 2)) := fun p => by
    refine ⟨fun i => div_nonneg (add_nonneg (stdSimplex.zero_le p _) ?_) (hcut p).le, ?_⟩
    · split_ifs
      exacts [sub_nonneg.2 (min_le_left _ _), le_rfl]
    · simp only [foot, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
      rw [div_eq_one_iff_eq (hcut p).ne', ← stdSimplex.sum_eq_one p, Fin.sum_univ_succ (f := p)]
      ring
  have hc : ∀ i : Fin (n + 3), Continuous fun p : ClosedSimplex (n + 2) => p i := fun i =>
    (continuous_apply i).comp continuous_subtype_val
  have hshift : ∀ i : Fin (n + 2), Continuous fun p => if i = 0 then p 0 - cut p else 0 :=
      fun i => by
    by_cases hi : i = 0
    · simp only [if_pos hi]
      exact (hc 0).sub ((hc 0).min continuous_const)
    · simp only [if_neg hi]
      exact continuous_const
  let u : SingularSimplex (loopStage E r) (n + 2) :=
    G.comp ⟨fun p => (⟨foot p, hfoot p⟩, projIcc (0 : ℝ) 1 zero_le_one (2 * p 0)),
      ((continuous_pi fun i : Fin (n + 2) => ((hc i.succ).add (hshift i)).div
        (continuous_const.sub ((hc 0).min continuous_const)) fun p => (hcut p).ne').subtype_mk
          _).prodMk (continuous_projIcc.comp ((hc 0).const_mul 2))⟩
  refine ⟨u, fun t => ?_, fun i t => ?_⟩
  · have h0 : facetInclusion 0 t 0 = 0 := facetInclusion_apply_self 0 t
    show G (_, projIcc (0 : ℝ) 1 zero_le_one (2 * facetInclusion 0 t 0)) = τ t
    rw [h0, mul_zero, projIcc_left]
    refine (hG0 _).trans (congrArg τ (stdSimplex.ext (funext fun i => ?_)))
    show (facetInclusion 0 t i.succ +
      if i = 0 then facetInclusion 0 t 0 - cut _ else 0) / (1 - cut _) = t i
    have hc0 : cut (facetInclusion 0 t) = 0 := by simp only [cut, h0]; norm_num
    rw [hc0, h0, show (i.succ : Fin (n + 3)) = Fin.succAbove 0 i from
        (Fin.succAbove_zero_apply i).symm,
      facetInclusion_apply_succAbove]
    simp
  · show G (_, projIcc (0 : ℝ) 1 zero_le_one (2 * facetInclusion i.succ t 0)) = GenLoop.const
    by_cases hhalf : facetInclusion i.succ t 0 ≤ 1 / 2
    · refine hGf _ ⟨i, ?_⟩ _
      show (facetInclusion i.succ t i.succ + if i = 0 then _ - cut _ else 0) / _ = 0
      rw [facetInclusion_apply_self, show cut (facetInclusion i.succ t) =
        facetInclusion i.succ t 0 from min_eq_left hhalf]
      simp
    · rw [projIcc_of_right_le zero_le_one (by linarith [not_le.1 hhalf])]
      exact hG1 _

open scoped Simplicial

/-- A structure map on the simplex of a family. -/
theorem map_stageSimplex {m : ℕ} (φ : ⦋m⦌ ⟶ ⦋n⦌)
    (f : C(stdSimplex ℝ (Fin (n + 1)), loopStage E q)) :
    (infiniteLoop.obj E).map φ.op (stageSimplex f) =
      stageSimplex (f.comp ⟨stdSimplex.map φ.toOrderHom, stdSimplex.continuous_map _⟩) :=
  (NatTrans.naturality_apply (colimit.ι (loopSystem E) q) φ.op (singSimplex f)).symm

/-- A family with frontier at the constant loop is based. -/
theorem δ_stageSimplex {τ : SingularSimplex (loopStage E q) (n + 1)}
    (hτ : ∀ t ∈ simplexFrontier (n + 1), τ t = GenLoop.const) (i : Fin (n + 2)) :
    (infiniteLoop.obj E).δ i (stageSimplex τ) =
      (infiniteLoop.obj E).map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op (baseVertex E) := by
  refine (map_stageSimplex (SimplexCategory.δ i) τ).trans ?_
  rw [map_baseVertex q n]
  exact congrArg stageSimplex (ContinuousMap.ext fun t => hτ _ ⟨i, facetInclusion_apply_self i t⟩)

/-- A simplex with a face at the base vertex lies in its component. -/
theorem mem_baseComponent {z : (infiniteLoop.obj E) _⦋n + 1⦌} (i : Fin (n + 2))
    (h : (infiniteLoop.obj E).δ i z = basePoint (baseVertex E) n) :
    z ∈ (vertexComponent (infiniteLoop.obj E) (baseVertex E)).obj (op ⦋n + 1⦌) := by
  refine HigherCat.mem_componentsSubcomplex_of_vertex ((SimplexCategory.δ i).toOrderHom 0) ?_
  refine Set.mem_singleton_iff.2 (congrArg SSet.π₀.mk ?_)
  show (infiniteLoop.obj E).map _ z = _
  rw [show SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ ((SimplexCategory.δ i).toOrderHom 0) =
      SimplexCategory.const ⦋0⦌ ⦋n⦌ 0 ≫ SimplexCategory.δ i from rfl, op_comp,
    Functor.map_comp_apply]
  exact (congrArg ((infiniteLoop.obj E).map _) h).trans
      ((map_basePoint _ _).trans (basePoint_zero _))

/-- The based simplex of a family. -/
def familySimplex {τ : SingularSimplex (loopStage E q) (n + 1)}
    (hτ : ∀ t ∈ simplexFrontier (n + 1), τ t = GenLoop.const) : (baseComponent E) _⦋n + 1⦌ :=
  ⟨stageSimplex τ, mem_baseComponent 0 (δ_stageSimplex hτ 0)⟩

/-- The based simplex is based. -/
theorem isBased_familySimplex {τ : SingularSimplex (loopStage E q) (n + 1)}
    (hτ : ∀ t ∈ simplexFrontier (n + 1), τ t = GenLoop.const) :
    IsBased (componentMonoid E).one (familySimplex hτ) := fun i =>
  Subtype.ext (δ_stageSimplex hτ i)

/-- The class in rational homology of a family. -/
def familySphere {τ : SingularSimplex (loopStage E q) (n + 1)}
    (hτ : ∀ t ∈ simplexFrontier (n + 1), τ t = GenLoop.const) :
    homol (freeS.obj (baseComponent E)) (n + 1) :=
  sphereClass (componentMonoid E).one (familySimplex hτ) (isBased_familySimplex hτ)

/-- A family as a family at any later stage. -/
theorem exists_family_of_le {τ : SingularSimplex (loopStage E q) (n + 1)}
    (hτ : ∀ t ∈ simplexFrontier (n + 1), τ t = GenLoop.const) (h : q ≤ r) :
    ∃ (τ' : SingularSimplex (loopStage E r) (n + 1))
      (hτ' : ∀ t ∈ simplexFrontier (n + 1), τ' t = GenLoop.const),
      familySimplex hτ' = familySimplex hτ ∧ familyClass hτ' = familyClass hτ := by
  obtain ⟨j, rfl⟩ := Nat.le.dest h
  exact ⟨_, frontier_stageUp hτ j, Subtype.ext (stageSimplex_stageUp τ j),
    familyClass_stageUp hτ j⟩

/-- Families with the same simplex agree at all late stages. -/
theorem exists_stageUp_eq {f g : C(stdSimplex ℝ (Fin (n + 1)), loopStage E q)}
    (h : stageSimplex f = stageSimplex g) :
    ∃ j, ∀ l, j ≤ l → (stageUp E q l).comp f = (stageUp E q l).comp g := by
  obtain ⟨s, hs, hs', e⟩ := ι_infiniteLoop_eq_iff.1 h
  obtain ⟨j, rfl⟩ := Nat.le.dest hs
  rw [Subsingleton.elim (homOfLE hs') (homOfLE hs), Subsingleton.elim (homOfLE hs)
    (homOfLE (q.le_add_right j)), loopSystem_map_stageUp] at e
  refine ⟨j, fun l hl => ?_⟩
  induction l, hl using Nat.le_induction
  · exact ((loopStage E (q + j)).toSSetObjEquiv (op ⦋n⦌)).symm.injective
      ((toSSet_map_symm _ f).symm.trans (e.trans (toSSet_map_symm _ g)))
  · rename_i l _ ih
    exact congrArg (fun φ => (loopStageSucc E (q + l)).hom.comp φ) ih

/-- Every based simplex is the simplex of a family at all late stages. -/
theorem exists_familySimplex_eq {s : (baseComponent E) _⦋n + 1⦌}
    (hs : IsBased (componentMonoid E).one s) :
    ∃ (q : ℕ) (τ : SingularSimplex (loopStage E q) (n + 1))
      (hτ : ∀ t ∈ simplexFrontier (n + 1), τ t = GenLoop.const), familySimplex hτ = s := by
  obtain ⟨q, f, hf⟩ := exists_stageSimplex_eq s.1
  have hface : ∀ i : Fin (n + 2), stageSimplex (f.comp (facetInclusion i)) =
      stageSimplex (ContinuousMap.const _ (GenLoop.const : loopStage E q)) := fun i => by
    rw [← map_baseVertex q n]
    refine (map_stageSimplex (SimplexCategory.δ i) f).symm.trans ?_
    rw [hf]
    exact congrArg Subtype.val (hs i)
  choose j hj using fun i => exists_stageUp_eq (hface i)
  have hτ : ∀ t ∈ simplexFrontier (n + 1),
      ((stageUp E q (∑ i, j i)).comp f) t = GenLoop.const := by
    rintro t ⟨i, hi⟩
    obtain ⟨v, rfl⟩ := exists_facetInclusion_eq hi
    exact (DFunLike.congr_fun
      (hj i _ (Finset.single_le_sum (fun k _ => Nat.zero_le (j k)) (Finset.mem_univ i))) v).trans
        (stageUp_const q _)
  exact ⟨_, _, hτ, Subtype.ext ((stageSimplex_stageUp f _).trans hf)⟩

/-- A product of families. -/
theorem exists_family_mul {τ : SingularSimplex (loopStage E q) (n + 1)}
    (hτ : ∀ t ∈ simplexFrontier (n + 1), τ t = GenLoop.const)
    {τ' : SingularSimplex (loopStage E r) (n + 1)}
    (hτ' : ∀ t ∈ simplexFrontier (n + 1), τ' t = GenLoop.const) :
    ∃ (s : ℕ) (ρ : SingularSimplex (loopStage E s) (n + 1))
      (hρ : ∀ t ∈ simplexFrontier (n + 1), ρ t = GenLoop.const),
      familySimplex hρ =
          (componentMonoid E).mul.app (op ⦋n + 1⦌) (familySimplex hτ, familySimplex hτ') ∧
        familyClass hρ = familyClass hτ + familyClass hτ' := by
  obtain ⟨μ, hμ, eμ, cμ⟩ := exists_family_of_le hτ (le_max_left q r)
  obtain ⟨μ', hμ', eμ', cμ'⟩ := exists_family_of_le hτ' (le_max_right q r)
  let m := max q r
  have hup : ∀ {υ : SingularSimplex (loopStage E m) (n + 1)},
      (∀ t ∈ simplexFrontier (n + 1), υ t = GenLoop.const) →
      ∀ t ∈ simplexFrontier (n + 1), ((suspendTwice E m).comp υ) t = GenLoop.const :=
    fun hυ t ht => (congrArg (suspendTwice E m) (hυ t ht)).trans
      ((congrArg (E.suspendLoop (m + 1) (m + 1)) (E.suspendLoop_const m m)).trans
        (E.suspendLoop_const _ _))
  let ρ : SingularSimplex (loopStage E (m + 2)) (n + 1) :=
    (concatTwice lastCoordinate m).comp (μ.prodMk μ')
  have hρ : ∀ t ∈ simplexFrontier (n + 1), ρ t = GenLoop.const := fun t ht => by
    show GenLoop.transAt _ (suspendTwice E m (μ t)) (suspendTwice E m (μ' t)) = _
    exact ((congrArg₂ (GenLoop.transAt _) (hup hμ t ht) (hup hμ' t ht)).trans (transAt_const _))
  refine ⟨m + 2, ρ, hρ, Subtype.ext ?_, ?_⟩
  · rw [← eμ, ← eμ']
    exact (concatMul_stageSimplex lastCoordinate μ μ').symm
  · rw [← cμ, ← cμ', ← familyClass_suspendTwice hμ (hup hμ),
      ← familyClass_suspendTwice hμ' (hup hμ')]
    exact familyClass_transAt (lastCoordinate.index m) (hup hμ) (hup hμ') hρ fun t => rfl

/-- The unit of the component is idempotent. -/
theorem componentMonoid_mul_one (E : SequentialSpectrum.{0}) :
    (componentMonoid E).mul.app (op ⦋0⦌) ((componentMonoid E).one, (componentMonoid E).one) =
      (componentMonoid E).one :=
  Subtype.ext (concatMul_baseVertex lastCoordinate)

/-- The multiples of a family. -/
theorem exists_family_power {τ : SingularSimplex (loopStage E q) (n + 1)}
    (hτ : ∀ t ∈ simplexFrontier (n + 1), τ t = GenLoop.const) (k : ℕ) :
    ∃ (s : ℕ) (ρ : SingularSimplex (loopStage E s) (n + 1))
      (hρ : ∀ t ∈ simplexFrontier (n + 1), ρ t = GenLoop.const),
      familySimplex hρ = ((componentMonoid E).power k).app (op ⦋n + 1⦌) (familySimplex hτ) ∧
        familyClass hρ = k • familyClass hτ ∧ familySphere hρ = k • familySphere hτ := by
  induction k with
  | zero =>
    have e : familySimplex (E := E) (q := 0) (n := n) (τ := ContinuousMap.const _ GenLoop.const)
        (fun _ _ => rfl) = basePoint (componentMonoid E).one (n + 1) :=
      Subtype.ext (map_baseVertex 0 (n + 1)).symm
    refine ⟨0, _, fun _ _ => rfl, e, familyClass_const.trans (zero_nsmul _).symm, ?_⟩
    exact ((sphereClass_congr rfl e (isBased_familySimplex _)).trans
      (sphereClass_basePoint _ n)).trans (zero_nsmul _).symm
  | succ k ih =>
    obtain ⟨s, ρ, hρ, es, cs, ws⟩ := ih
    obtain ⟨s', ρ', hρ', es', cs'⟩ := exists_family_mul hτ hρ
    refine ⟨s', ρ', hρ', es'.trans ?_, ?_, ?_⟩
    · rw [es]
      rfl
    · rw [cs', cs, succ_nsmul']
    · obtain ⟨hm, em⟩ := sphereClass_mul (componentMonoid E) (componentMonoid_mul_one E)
        (isBased_familySimplex hτ) (isBased_familySimplex hρ)
      refine ((sphereClass_congr rfl es' (isBased_familySimplex hρ')).trans em).trans ?_
      exact (congrArg (familySphere hτ + ·) ws).trans (succ_nsmul' _ _).symm

/-- A family with vanishing class bounds in the component. -/
theorem exists_filler_of_familyClass_eq_zero {τ : SingularSimplex (loopStage E q) (n + 1)}
    (hτ : ∀ t ∈ simplexFrontier (n + 1), τ t = GenLoop.const) (h : familyClass hτ = 0) :
    ∃ u : (baseComponent E) _⦋n + 2⦌, (baseComponent E).δ 0 u = familySimplex hτ ∧
      ∀ i : Fin (n + 2),
        (baseComponent E).δ i.succ u = basePoint (componentMonoid E).one (n + 1) := by
  obtain ⟨j, hj⟩ := exists_homotopic_const_of_familyClass_eq_zero hτ h
  obtain ⟨u, hu0, hu⟩ := exists_cone_family (frontier_stageUp hτ j) hj
  have hsucc : ∀ i : Fin (n + 2), (infiniteLoop.obj E).δ i.succ (stageSimplex u) =
      basePoint (baseVertex E) (n + 1) := fun i => by
    refine (map_stageSimplex (SimplexCategory.δ i.succ) u).trans ?_
    rw [basePoint, map_baseVertex (q + j) (n + 1)]
    exact congrArg stageSimplex (ContinuousMap.ext (hu i))
  refine ⟨⟨stageSimplex u, mem_baseComponent _ (hsucc 0)⟩, Subtype.ext ?_,
    fun i => Subtype.ext (hsucc i)⟩
  exact ((map_stageSimplex (SimplexCategory.δ 0) u).trans
    (congrArg stageSimplex (ContinuousMap.ext hu0))).trans (stageSimplex_stageUp τ j)

/-- A family with vanishing class has class zero in homology. -/
theorem familySphere_eq_zero {τ : SingularSimplex (loopStage E q) (n + 1)}
    (hτ : ∀ t ∈ simplexFrontier (n + 1), τ t = GenLoop.const) (h : familyClass hτ = 0) :
    familySphere hτ = 0 := by
  obtain ⟨u, hu0, hu⟩ := exists_filler_of_familyClass_eq_zero hτ h
  refine (classOf_eq_zero_iff _).2
    ⟨simplexElt u - simplexElt (basePoint (componentMonoid E).one (n + 2)), ?_⟩
  rw [boundaryMap_sub_basePoint, Fin.sum_univ_succ,
    Finset.sum_eq_zero fun i _ => by rw [hu i, sub_self, smul_zero], hu0, add_zero, Fin.val_zero,
    pow_zero, one_smul]
  rfl

/-- A family with torsion class has class zero in homology. -/
theorem familySphere_eq_zero_of_torsion {τ : SingularSimplex (loopStage E q) (n + 1)}
    (hτ : ∀ t ∈ simplexFrontier (n + 1), τ t = GenLoop.const) {b : ℕ} (hb : 0 < b)
    (h : b • familyClass hτ = 0) : familySphere hτ = 0 := by
  obtain ⟨s, ρ, hρ, -, cρ, wρ⟩ := exists_family_power hτ b
  have h0 := wρ.symm.trans (familySphere_eq_zero hρ (cρ.trans h))
  rw [← Nat.cast_smul_eq_nsmul ℚ] at h0
  exact (smul_eq_zero.1 h0).resolve_left (Nat.cast_ne_zero.2 hb.ne')

/-- A based simplex whose family has torsion class has a positive multiple whose sphere extends. -/
theorem exists_filler_power {τ : SingularSimplex (loopStage E q) (n + 1)}
    (hτ : ∀ t ∈ simplexFrontier (n + 1), τ t = GenLoop.const) {b : ℕ} (hb : 0 < b)
    (h : b • familyClass hτ = 0) :
    ∃ k > 0, ∃ c, (∂Δ[n + 2]).ι ≫ c =
      faceSphere (componentMonoid E).one (familySimplex hτ) (isBased_familySimplex hτ) ≫
        (componentMonoid E).power k := by
  obtain ⟨s, ρ, hρ, eρ, cρ, -⟩ := exists_family_power hτ b
  obtain ⟨u, hu0, hu⟩ := exists_filler_of_familyClass_eq_zero hρ (cρ.trans h)
  refine ⟨b, hb, SSet.yonedaEquiv.symm u, ?_⟩
  have h1 := (componentMonoid E).power_app_one (componentMonoid_mul_one E) b
  rw [faceSphere_comp]
  refine faceSphere_eq_ι_comp _ (hu0.trans eρ) fun i => (hu i).trans ?_
  rw [h1]

end StableMappingClass
