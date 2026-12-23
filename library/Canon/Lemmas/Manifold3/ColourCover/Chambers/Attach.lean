/-
Attaching one chamber.
-/
import Canon.Lemmas.Manifold3.ColourCover.Chambers.Levels
import Canon.Lemmas.TopManifold.FlatSide

/-!
# Attaching one chamber

In the quotient by the deck group a new number adds one chamber at most.  It meets what is there
along the points of its discs that are descents, and what is there together with these points is
a manifold with them as boundary: in a chart the new chamber is one quarter.

## Main definitions

* `Manifold3.ColourPattern.halfChamber`: the part of a chamber that is added;
* `Manifold3.ColourPattern.HasHalfSpaces`: what a step adds is a half-space;
* `Manifold3.ColourPattern.quarterFold`: the straightening of the other three quarters.

## Main results

* `Manifold3.ColourPattern.levelImage_succ`: a step adds the half chamber;
* `Manifold3.ColourPattern.isEmbedding_rootChamber`;
* `Manifold3.ColourPattern.isFlatSideAt_compl_chamber`.
-/

attribute [-simp] CoxeterMatrix.toCoxeterSystem_simple

noncomputable section

open Set Topology TopManifold CoxeterExtension

namespace Manifold3.ColourPattern

variable {N W : Type} [TopologicalSpace N] [TopologicalSpace W] (P : ColourPattern N) (p : W → N)

/-- The points of a chamber off the rest whose discs are among the given ones. -/
def halfChamber (T : Set (P.LiftedFace p)) : Set W :=
  {w | p w ∉ P.rest ∧ mirrorsAt (P.mirrors p) w ⊆ T}

/-- The descents of an element. -/
abbrev descents (d : (P.faceGraph p).coxeterMatrix.Group) : Set (P.LiftedFace p) :=
  {u | (P.faceGraph p).cox.IsRightDescent d u}

/-- The points of a half chamber on discs. -/
def wall (T : Set (P.LiftedFace p)) : Set W :=
  {w | w ∈ P.halfChamber p T ∧ (mirrorsAt (P.mirrors p) w).Nonempty}

/-- Each added half chamber is a half-space over its points on discs. -/
def HasHalfSpaces : Prop :=
  ∀ d : (P.faceGraph p).coxeterMatrix.Group, d ≠ 1 →
    ∃ H : P.wall p (P.descents p d) × Ici (0 : ℝ) ≃ₜ P.halfChamber p (P.descents p d),
      ∀ x, (H (x, ⟨0, self_mem_Ici⟩) : W) = x

/-- The copy of a point in the quotient by the deck group. -/
abbrev rootChamber (d : (P.faceGraph p).coxeterMatrix.Group) (w : W) : P.RootQuotient p :=
  P.toRoot p (P.chamber p d w)

/-- The image of a level in the quotient by the deck group. -/
def levelImage (f : (P.faceGraph p).coxeterMatrix.Group → ℕ) (n : ℕ) :
    Set (P.RootQuotient p) :=
  P.toRoot p '' P.levelSet p f n

variable {P p} {f : (P.faceGraph p).coxeterMatrix.Group → ℕ}

/-- The images grow. -/
theorem monotone_levelImage : Monotone (P.levelImage p f) := fun _ _ h =>
  image_mono (monotone_levelSet h)

/-- The images are open. -/
theorem isOpen_levelImage [T2Space N] [T2Space W] [PreconnectedSpace W] (hp : IsCoveringMap p)
    (n : ℕ) : IsOpen (P.levelImage p f n) :=
  isOpenMap_toRoot _ (isOpen_levelSet hp n)

/-- A point lies in the image exactly when it lies in the set. -/
theorem IsLevel.toRoot_mem_levelImage_iff (hf : IsLevel f) {n : ℕ} {a : P.Chambers p} :
    P.toRoot p a ∈ P.levelImage p f n ↔ a ∈ P.levelSet p f n := by
  refine ⟨fun ⟨c, hc, h⟩ => ?_, mem_image_of_mem _⟩
  obtain ⟨δ, hδ⟩ := toRoot_eq_iff.1 h.symm
  exact hδ ▸ (hf.incl_smul_mem_levelSet_iff δ c).2 hc

/-- A new number that is not reached adds nothing. -/
theorem levelImage_succ_eq {n : ℕ} (h : ∀ d, f d ≠ f 1 + (n + 1)) :
    P.levelImage p f (n + 1) = P.levelImage p f n := by
  refine congrArg (P.toRoot p '' ·)
    (Subset.antisymm (fun a ha => ⟨ha.1, fun d w hd => ?_⟩) (monotone_levelSet (Nat.le_succ n)))
  have := ha.2 d w hd
  have := h d
  omega

variable {d : (P.faceGraph p).coxeterMatrix.Group}

/-- **Where the added points lie.**  A point of the added chamber with one of its neighbours
through discs that are descents is the point itself. -/
theorem IsLevel.eq_of_rootChamber_eq [PreconnectedSpace W] (hp : IsCoveringMap p) (hf : IsLevel f)
    (hd : d ≠ 1) {k : (P.faceGraph p).coxeterMatrix.Group}
    (hk : k ∈ setGroup (P.faceGraph p) (P.descents p d)) {x y : W}
    (hx : mirrorsAt (P.mirrors p) x ⊆ P.descents p d)
    (h : P.rootChamber p (d * k) x = P.rootChamber p d y) :
    x = y ∧ k ∈ setGroup (P.faceGraph p) (mirrorsAt (P.mirrors p) x) := by
  obtain ⟨δ, hδ⟩ := toRoot_eq_iff.1 h
  rw [incl_smul_chamber] at hδ
  obtain ⟨hxy, hmem⟩ := Development.cell_eq_cell.1 hδ
  rw [hxy] at hmem
  set j := k * ((autHom (P.isInvariant_faceGraph p) δ d)⁻¹ * (d * k))⁻¹
  have hj : j ∈ setGroup (P.faceGraph p) (P.descents p d) :=
    mul_mem hk (inv_mem (setGroup_mono _ hx hmem))
  have hdj : d * j = autHom (P.isInvariant_faceGraph p) δ d := by simp [j, mul_assoc]
  have hj1 : j = 1 := by
    by_contra h1
    have := (hf.mul_lt (fun u hu => hu) hj h1).1
    rw [hdj, hf.autHom_eq] at this
    exact lt_irrefl _ this
  rw [hj1, mul_one] at hdj
  obtain rfl : δ = 1 := eq_one_of_autHom_eq hp hd hdj.symm
  rw [one_smul] at hxy
  rw [map_one, MulAut.one_apply, inv_mul_cancel_left] at hmem
  exact ⟨hxy.symm, hmem⟩

/-- The added points of a chamber are different. -/
theorem IsLevel.injOn_rootChamber [PreconnectedSpace W] (hp : IsCoveringMap p) (hf : IsLevel f)
    (hd : d ≠ 1) : InjOn (P.rootChamber p d) (P.halfChamber p (P.descents p d)) :=
  fun x hx y _ h => (hf.eq_of_rootChamber_eq hp hd (one_mem _) hx.2 (by rwa [mul_one])).1

/-- The half chamber with its number lies in that level and not in the one before. -/
theorem IsLevel.rootChamber_mem (hf : IsLevel f) {n : ℕ} (hd : f d = f 1 + (n + 1)) {w : W}
    (hw : w ∈ P.halfChamber p (P.descents p d)) :
    P.rootChamber p d w ∈ P.levelImage p f (n + 1) ∧
      P.rootChamber p d w ∉ P.levelImage p f n := by
  refine ⟨hf.toRoot_mem_levelImage_iff.2 (chamber_mem_levelSet_iff.2 ⟨hw.1, fun k hk => ?_⟩),
    fun h => ?_⟩
  · rcases eq_or_ne k 1 with rfl | h1
    · rw [mul_one]; exact hd.le
    · exact (hf.mul_lt hw.2 hk h1).1.le.trans hd.le
  · have := (hf.toRoot_mem_levelImage_iff.1 h).2 d w rfl
    omega

/-- **A step adds the half chamber.** -/
theorem IsLevel.levelImage_succ (hf : IsLevel f) {n : ℕ} (hd : f d = f 1 + (n + 1)) :
    P.levelImage p f (n + 1) =
      P.levelImage p f n ∪ P.rootChamber p d '' P.halfChamber p (P.descents p d) := by
  refine Subset.antisymm ?_ (union_subset (monotone_levelImage (Nat.le_succ n))
    (image_subset_iff.2 fun w hw => (hf.rootChamber_mem hd hw).1))
  rintro _ ⟨a, ha, rfl⟩
  by_cases ha' : a ∈ P.levelSet p f n
  · exact Or.inl ⟨a, ha', rfl⟩
  · obtain ⟨e, x, hex, hfe⟩ : ∃ e x, P.chamber p e x = a ∧ f 1 + n < f e := by
      by_contra! h
      exact ha' ⟨ha.1, h⟩
    have hfe' : f e = f 1 + (n + 1) := by
      have := ha.2 e x hex
      omega
    obtain ⟨δ, hδ⟩ := (hf.eq_iff d e).1 (hd.trans hfe'.symm)
    refine Or.inr ⟨δ⁻¹ • x, ?_, ?_⟩
    · have hmem : P.chamber p d (δ⁻¹ • x) ∈ P.levelSet p f (n + 1) := by
        refine (hf.incl_smul_mem_levelSet_iff δ _).1 ?_
        rw [incl_smul_chamber, hδ, smul_inv_smul, hex]
        exact ha
      exact ⟨hmem.1, hf.mirrors_subset_descents hd hmem⟩
    · exact (toRoot_eq_iff.2 ⟨δ, by rw [incl_smul_chamber, hδ, smul_inv_smul, hex]⟩).symm

variable [T2Space N] [T2Space W] [PreconnectedSpace W]

/-- The sheet round a point of the added chamber. -/
theorem exists_sheet (hp : IsCoveringMap p) {w : W}
    (hw : w ∈ P.halfChamber p (P.descents p d)) {O : Set W} (hO : IsOpen O) (hwO : w ∈ O) :
    ∃ (O' : Set W) (S : Set (P.RootQuotient p)), IsOpen S ∧ P.rootChamber p d w ∈ S ∧
      O' ⊆ O ∧ (∀ x ∈ O', p x ∉ P.rest ∧
        mirrorsAt (P.mirrors p) x ⊆ mirrorsAt (P.mirrors p) w) ∧
      ∀ y ∈ S, ∃ k ∈ setGroup (P.faceGraph p) (mirrorsAt (P.mirrors p) w), ∃ x ∈ O',
        P.rootChamber p (d * k) x = y := by
  obtain ⟨O₁, hO₁, hwO₁, -, hOA, -⟩ := exists_small_nhd (P := P) hp w
  set O' := O₁ ∩ O ∩ p ⁻¹' P.restᶜ
  have hO' : IsOpen O' :=
    (hO₁.inter hO).inter (isClosed_closure.isOpen_compl.preimage hp.continuous)
  have hO'A : ∀ x ∈ O', mirrorsAt (P.mirrors p) x ⊆ mirrorsAt (P.mirrors p) w :=
    fun x hx => hOA x hx.1.1
  refine ⟨O', P.toRoot p '' {u | ∃ k ∈ setGroup (P.faceGraph p) (mirrorsAt (P.mirrors p) w),
    ∃ x ∈ O', P.chamber p (d * k) x = u}, isOpenMap_toRoot _ (MirrorSpace.isOpen_sheet hO' hO'A d),
    ⟨_, ⟨1, one_mem _, w, ⟨⟨hwO₁, hwO⟩, hw.1⟩, by rw [mul_one]⟩, rfl⟩,
    fun x hx => hx.1.2, fun x hx => ⟨hx.2, hO'A x hx⟩, ?_⟩
  rintro _ ⟨_, ⟨k, hk, x, hx, rfl⟩, rfl⟩
  exact ⟨k, hk, x, hx, rfl⟩

/-- **The half chamber sits in the quotient as a subspace.** -/
theorem IsLevel.isEmbedding_rootChamber (hp : IsCoveringMap p) (hf : IsLevel f) (hd : d ≠ 1) :
    IsEmbedding fun w : P.halfChamber p (P.descents p d) => P.rootChamber p d w := by
  have hc : Continuous fun w : P.halfChamber p (P.descents p d) => P.rootChamber p d w :=
    continuous_quotient_mk'.comp ((MirrorSpace.continuous_cell d).comp continuous_subtype_val)
  refine ⟨isInducing_iff_nhds.2 fun w => le_antisymm (hc.tendsto w).le_comap fun s hs => ?_,
    fun x y h => Subtype.ext (hf.injOn_rootChamber hp hd x.2 y.2 h)⟩
  obtain ⟨s', hs', hsub⟩ := (mem_nhds_subtype _ w s).1 hs
  obtain ⟨O, hOs, hO, hwO⟩ := mem_nhds_iff.1 hs'
  obtain ⟨O', S, hS, hwS, hO'O, hO'A, hcov⟩ := exists_sheet hp w.2 hO hwO
  refine Filter.mem_comap.2 ⟨S, hS.mem_nhds hwS, fun y hy => ?_⟩
  obtain ⟨k, hk, x, hx, he⟩ := hcov _ hy
  obtain ⟨hxy, -⟩ := hf.eq_of_rootChamber_eq hp hd (setGroup_mono _ w.2.2 hk)
    ((hO'A x hx).2.trans w.2.2) he
  exact hsub (hOs (hxy ▸ hO'O hx))

omit [PreconnectedSpace W] in
/-- The points without discs make an open set. -/
theorem isOpen_setOf_mirrorsAt_eq_empty (hp : IsCoveringMap p) :
    IsOpen {w : W | mirrorsAt (P.mirrors p) w = ∅} := by
  have : {w : W | mirrorsAt (P.mirrors p) w = ∅} = (⋃ u, P.mirrors p u)ᶜ := by
    ext w
    simp [mirrorsAt, eq_empty_iff_forall_notMem]
  exact this ▸ ((P.locallyFinite_liftedFace hp).isClosed_iUnion
    (isClosed_mirrors hp)).isOpen_compl

/-- The interior points of the added chamber make an open set. -/
theorem isOpen_rootChamber_image (hp : IsCoveringMap p) :
    IsOpen (P.rootChamber p d ''
      {w | p w ∉ P.rest ∧ mirrorsAt (P.mirrors p) w = ∅}) := by
  refine isOpen_iff_forall_mem_open.2 ?_
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨O', S, hS, hwS, -, hO'A, hcov⟩ := exists_sheet (d := d) hp
    (show w ∈ P.halfChamber p (P.descents p d) from ⟨hw.1, hw.2.subset.trans (empty_subset _)⟩)
    isOpen_univ (mem_univ w)
  refine ⟨S, fun y hy => ?_, hS, hwS⟩
  obtain ⟨k, hk, x, hx, rfl⟩ := hcov y hy
  rw [hw.2, setGroup, image_empty, Subgroup.closure_empty, Subgroup.mem_bot] at hk
  exact ⟨x, ⟨(hO'A x hx).1, eq_empty_of_subset_empty (hw.2 ▸ (hO'A x hx).2)⟩, by rw [hk, mul_one]⟩

/-- The last coordinate of the straightening: minus the smaller signed side coordinate. -/
def quarterDepth (c : Bool → Bool) (z : EuclideanHalfSpace 3) : ℝ :=
  -min (sgn (c true) * z.1 1) (sgn (c false) * z.1 2)

/-- **The straightening.**  Off the side of the third coordinate the part where the two signed
coordinates are not both positive is carried to a half-space. -/
def quarterFold (c : Bool → Bool) :
    OpenPartialHomeomorph (EuclideanHalfSpace 3) (EuclideanSpace ℝ (Fin 2) × ℝ) where
  toFun z := (!₂[z.1 0, sgn (c true) * z.1 1 - sgn (c false) * z.1 2], quarterDepth c z)
  invFun v := ⟨!₂[|v.1 0|, sgn (c true) * (max (v.1 1) 0 - v.2),
    sgn (c false) * (max (-v.1 1) 0 - v.2)], abs_nonneg _⟩
  source := {z | 0 < z.1 0}
  target := {v | 0 < v.1 0}
  map_source' z hz := by simpa using hz
  map_target' v hv := by simp [ne_of_gt (show 0 < v.1 0 from hv)]
  left_inv' z hz := by
    apply Subtype.ext
    ext i
    have h0 : |z.1 0| = z.1 0 := abs_of_pos hz
    have hd : ∀ s t : ℝ, max (s - t) 0 + min s t = s := fun s t => by
      rcases le_total s t with h | h
      · rw [max_eq_right (by linarith), min_eq_left h, zero_add]
      · rw [max_eq_left (by linarith), min_eq_right h, sub_add_cancel]
    fin_cases i
    · simpa using h0
    · simp [quarterDepth, hd, ← mul_assoc]
    · have := hd (sgn (c false) * z.1 2) (sgn (c true) * z.1 1)
      rw [min_comm] at this
      simp [quarterDepth, this, ← mul_assoc]
  right_inv' v hv := by
    have h0 : |v.1 0| = v.1 0 := abs_of_pos hv
    refine Prod.ext ?_ ?_
    · ext i
      fin_cases i
      · simpa using h0
      · simp [← mul_assoc]
    · simp only [quarterDepth]
      simp [← mul_assoc]
      rcases le_total (v.1 1) 0 with h | h
      · rw [max_eq_right h, max_eq_left (by linarith), min_eq_left (by linarith)]
        ring
      · rw [max_eq_left h, max_eq_right (by linarith), min_eq_right (by linarith)]
        ring
  open_source := isOpen_lt continuous_const (by fun_prop)
  open_target := isOpen_lt continuous_const (by fun_prop)
  continuousOn_toFun := by
    refine Continuous.continuousOn ?_
    unfold quarterDepth
    fun_prop
  continuousOn_invFun := by
    refine Continuous.continuousOn ?_
    fun_prop

/-- **In a chart the added chamber is one quarter**, so what is left is flat along its discs. -/
theorem IsLevel.isFlatSideAt_compl_chamber [SimplyConnectedSpace W] [LocallyPathConnectedSpace W]
    (hp : IsCoveringMap p) (hps : Function.Surjective p) (hcol : ∀ b, ∃ f, P.colour f = b)
    (hN : IsTopologicalManifold 3 N) (hf : IsLevel f) (hd : d ≠ 1) {w : W}
    (hw : w ∈ P.halfChamber p (P.descents p d))
    (hne : (mirrorsAt (P.mirrors p) w).Nonempty) :
    IsFlatSideAt 2 ((P.rootChamber p d '' {x | p x ∉ P.rest ∧ mirrorsAt (P.mirrors p) x = ∅})ᶜ)
      (P.rootChamber p d w) := by
  obtain ⟨φ, hφ, e, hve, hx, he, -⟩ :=
    exists_chart_rootQuotient hp hps hcol (P.rootChamber p d w)
  obtain ⟨O', S, hS, hwS, hO'O, hO'A, hcov⟩ := exists_sheet hp hw
    (φ.open_source.preimage hp.continuous) (show p w ∈ φ.source from hx)
  set c := P.parity p d
  let Φ := ((e.restrOpen S hS).trans (liftChart hφ)).trans (quarterFold c)
  have hval : ∀ k, ∀ x ∈ p ⁻¹' φ.source,
      liftChart hφ (e (P.rootChamber p (d * k) x)) = mirror (φ (p x)) (P.parity p (d * k)) :=
    fun k x hx => by rw [he]; exact liftChart_mk hφ hx _
  have hz0 : ∀ k, ∀ x ∈ O', 0 < (mirror (φ (p x)) (P.parity p (d * k))).1 0 := fun k x hx => by
    have h := (hO'A x hx).1
    rw [mem_rest_iff hφ hN (hO'O hx)] at h
    simpa [mirror] using lt_of_le_of_ne ((φ (p x)).2 2) (Ne.symm h)
  have hcoord : ∀ k, ∀ x ∈ O', ∀ b, sgn (c b) * (mirror (φ (p x)) (P.parity p (d * k))).1
      (halfCoord b) = sgn (c b) * sgn (P.parity p (d * k) b) * (φ (p x)).1 (sideCoord b) :=
    fun k x hx b => by rw [mirror_halfCoord, mul_assoc]
  refine ⟨Φ, ?_, ?_, ?_⟩
  · refine ⟨⟨⟨hve, hwS⟩, ?_⟩, ?_⟩
    · show e (P.rootChamber p d w) ∈ (liftChart hφ).source
      rw [he]
      exact hx
    · show 0 < (liftChart hφ (e (P.rootChamber p d w))).1 0
      obtain ⟨k, hk, x, hx', hkx⟩ := hcov _ hwS
      rw [← hkx, hval k x (hO'O hx')]
      exact hz0 k x hx'
  · show quarterDepth c (liftChart hφ (e (P.rootChamber p d w))) = 0
    have h := hval 1 w hx
    rw [mul_one] at h
    rw [h, quarterDepth, neg_eq_zero]
    obtain ⟨u, hu⟩ := hne
    have h0 := (hφ (p w) hx (P.colour u.1.1)).1 (P.mem_colourSet.2 ⟨u.1.1, rfl, u.mem_face hu⟩)
    have hm := mirror_halfCoord (φ (p w)) c
    have hnn : ∀ b, 0 ≤ sgn (c b) * (mirror (φ (p w)) c).1 (halfCoord b) := fun b => by
      rw [hm, ← mul_assoc, sgn_mul_self, one_mul]
      exact (φ (p w)).2 _
    have hz : sgn (c (P.colour u.1.1)) *
        (mirror (φ (p w)) c).1 (halfCoord (P.colour u.1.1)) = 0 := by
      rw [hm, h0, mul_zero, mul_zero]
    refine le_antisymm ?_ (le_min (hnn true) (hnn false))
    cases hcu : P.colour u.1.1 <;> rw [hcu] at hz
    · exact (min_le_right _ _).trans hz.le
    · exact (min_le_left _ _).trans hz.le
  · rintro y ⟨⟨⟨-, hyS⟩, -⟩, -⟩
    obtain ⟨k, hk, x, hx', rfl⟩ := hcov y hyS
    show 0 ≤ quarterDepth c (liftChart hφ (e (P.rootChamber p (d * k) x))) ↔ _
    rw [hval k x (hO'O hx'), quarterDepth, neg_nonneg]
    have hxT : mirrorsAt (P.mirrors p) x ⊆ P.descents p d := (hO'A x hx').2.trans hw.2
    constructor
    · rintro hmin ⟨x', ⟨-, hx'e⟩, hxx'⟩
      obtain ⟨rfl, hk'⟩ := hf.eq_of_rootChamber_eq hp hd (setGroup_mono _ hw.2 hk) hxT hxx'.symm
      rw [hx'e, setGroup, image_empty, Subgroup.closure_empty, Subgroup.mem_bot] at hk'
      subst hk'
      have hpos : ∀ b, 0 < sgn (c b) * (mirror (φ (p x)) (P.parity p (d * 1))).1 (halfCoord b) :=
        fun b => by
          rw [hcoord 1 x hx' b, mul_one, sgn_mul_self, one_mul]
          refine lt_of_le_of_ne ((φ (p x)).2 _) fun h => ?_
          obtain ⟨g, -, hg⟩ := P.mem_colourSet.1 ((hφ _ (hO'O hx') b).2 h.symm)
          exact hx'e.subset (show P.liftedFace g x hg ∈ mirrorsAt (P.mirrors p) x from P.mem_liftedFace hg)
      exact absurd hmin (not_le.2 (lt_min (hpos true) (hpos false)))
    · intro hnot
      by_contra hmin
      have hpos : ∀ b, 0 < sgn (c b) *
          (mirror (φ (p x)) (P.parity p (d * k))).1 (halfCoord b) := fun b => by
        cases b
        · exact lt_of_lt_of_le (not_le.1 hmin) (min_le_right _ _)
        · exact lt_of_lt_of_le (not_le.1 hmin) (min_le_left _ _)
      have hpar : ∀ b, P.parity p (d * k) b = c b ∧ (φ (p x)).1 (sideCoord b) ≠ 0 := fun b => by
        have h := hpos b
        rw [hcoord k x hx' b] at h
        refine ⟨?_, fun h0 => by simp [h0] at h⟩
        have := (φ (p x)).2 (sideCoord b)
        cases hc : c b <;> cases hpk : P.parity p (d * k) b <;>
          first
          | rfl
          | (simp [hc, hpk, sgn] at h; linarith)
      have hk1 : k = 1 := MirrorSpace.eq_one_of_mem_setGroup_of_even adj_of_mem colour_ne_of_adj hk
        fun b => by
          have := parity_eq_iff.1 (hpar b).1
          rwa [map_mul, mul_eq_left] at this
      subst hk1
      refine hnot ⟨x, ⟨(hO'A x hx').1, eq_empty_of_forall_notMem fun u hu => ?_⟩, by rw [mul_one]⟩
      exact (hpar _).2 ((hφ _ (hO'O hx') _).1
        (P.mem_colourSet.2 ⟨u.1.1, rfl, u.mem_face hu⟩))

end Manifold3.ColourPattern

end
