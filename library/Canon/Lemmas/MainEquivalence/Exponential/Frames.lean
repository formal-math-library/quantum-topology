import Canon.Lemmas.LanglandsStatement.Whittaker.ExponentialLaws

/-!
# The frames of an exponential crystal

At a semifree algebra with a class, an exponential crystal on the affine line has a frame for each
cycle that lifts the class. The frames of two lifts differ by the exponential of their difference,
and maps of points carry frames to frames. This reads the definition in terms of pairs of a semifree
algebra and a semifree module.

## Main definitions and results

* `LanglandsStatement.LiftsClass`: the lifts of a class.
* `LanglandsStatement.IsExponentialDModule.exists_frames`: the frames.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet DerivedGeometry InfinityCat CommDGAlgCat

namespace LanglandsStatement

section Level

variable {k : Type u} [CommRing k] (M : SemifreeTuple k) (j : Fin M.index.card)

/-- The elements of a module of a tuple inject into those at level zero. -/
theorem injective_toLevel :
    Function.Injective ((M.obj j).toBaseChange (levelConstants M).hom) := by
  have hφ := DGModule.constIncl_zero_bijective (R := M.alg.1)
  exact Finsupp.mapRange_injective (levelConstants M).hom.toAlgHom (map_zero _) hφ.1

/-- A cycle at level zero is that of one cycle. -/
theorem surjective_levelCycle : Function.Surjective (levelCycle M j) := by
  intro z
  let φ := levelConstants M
  obtain ⟨⟨x, hx⟩, e⟩ := (M.constantAt_bijective j 0).2 ⟨z.1, z.2.1⟩
  have e' : (M.obj j).toBaseChange φ.hom x = z.1 := congrArg Subtype.val e
  have hxd : (M.obj j).toDGModule.d x = 0 := injective_toLevel M j
    (((M.obj j).toBaseChange_d φ.hom x).trans
      ((congrArg (levelModule M j).d e').trans (z.2.2.trans (map_zero _).symm)))
  exact ⟨⟨x, hx, hxd⟩, Subtype.ext e'⟩

/-- An element is a boundary when it is one at level zero. -/
theorem mem_boundaries_of_level {n : ℤ} {x : (M.obj j).toDGModule.carrier}
    (h : (M.obj j).toBaseChange (levelConstants M).hom x ∈ (levelModule M j).boundaries n) :
    x ∈ (M.obj j).toDGModule.boundaries n := by
  let φ := levelConstants M
  obtain ⟨y', hy', ey⟩ := AddSubgroup.mem_map.1 h
  obtain ⟨⟨y, hy⟩, e⟩ := (M.constantAt_bijective j (n + 1)).2 ⟨y', hy'⟩
  have e' : (M.obj j).toBaseChange φ.hom y = y' := congrArg Subtype.val e
  have hd : (M.obj j).toDGModule.d y = x := injective_toLevel M j
    (((M.obj j).toBaseChange_d φ.hom y).trans ((congrArg (levelModule M j).d e').trans ey))
  exact AddSubgroup.mem_map.2 ⟨y, hy, hd⟩

/-- Relations of classes may be read at level zero. -/
theorem mk_eq_smul_of_levelCycle {v w : (M.obj j).toDGModule.cycles 0} {c : M.alg.1.zeroHomology}
    (h : (QuotientAddGroup.mk (levelCycle M j v) : (levelModule M j).homology 0) =
      zeroHomologyMap (levelConstants M) c • QuotientAddGroup.mk (levelCycle M j w)) :
    (QuotientAddGroup.mk v : (M.obj j).toDGModule.homology 0) = c • QuotientAddGroup.mk w := by
  let g := DGModule.homologyMapAlong (levelConstants M) (toLevel M j) 0
  have hg : ∀ u, g (QuotientAddGroup.mk u) = QuotientAddGroup.mk (levelCycle M j u) := fun u =>
    congrArg QuotientAddGroup.mk (Subtype.ext rfl)
  have hi : Function.Injective g := by
    refine (injective_iff_map_eq_zero g).2 fun x hx => ?_
    obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective x
    rw [hg] at hx
    have hb := (QuotientAddGroup.eq_zero_iff (N := ((levelModule M j).boundaries 0).addSubgroupOf
      ((levelModule M j).cycles 0)) _).1 hx
    exact (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_addSubgroupOf.2
      (mem_boundaries_of_level M j (AddSubgroup.mem_addSubgroupOf.1 hb)))
  refine hi (((hg v).trans h).trans ?_)
  rw [← hg]
  exact (g.map_smulₛₗ c _).symm

/-- A cycle is a frame when it is one at level zero. -/
theorem isFrame_of_levelCycle {v : (M.obj j).toDGModule.cycles 0}
    (hv : IsFrame (R := (tensorForms M.alg.1).obj (op ⦋0⦌)) (levelModule M j) (levelCycle M j v)) :
    IsFrame (R := M.alg.1) (M.obj j).toDGModule v := by
  let φ := levelConstants M
  have hφ := DGModule.constIncl_zero_bijective (R := M.alg.1)
  have hι := injective_toLevel M j
  have hsmul : ∀ r u, (M.obj j).toBaseChange φ.hom (r • u) =
      φ.hom.toAlgHom r • (M.obj j).toBaseChange φ.hom u := (M.obj j).toBaseChange_smul φ.hom
  have hpre : ∀ {n : ℤ} {r' : ((tensorForms M.alg.1).obj (op ⦋0⦌)).obj.carrier},
      r' ∈ ((tensorForms M.alg.1).obj (op ⦋0⦌)).obj.deg n →
        ∃ r ∈ M.alg.1.obj.deg n, φ.hom.toAlgHom r = r' := fun {n r'} hr' => by
    obtain ⟨r, rfl⟩ := hφ.2 r'
    refine ⟨r, ?_, rfl⟩
    rw [← hφ.1 ((CommDGAlgCat.map_decompose φ r n).trans (DirectSum.decompose_of_mem_same _ hr'))]
    exact Subtype.property _
  intro n
  refine ⟨fun z hz => ?_, fun r hr hd hb => ?_⟩
  · have hz' : (M.obj j).toBaseChange φ.hom z ∈ (levelModule M j).cycles n :=
      ⟨(M.obj j).toBaseChange_mem _ hz.1, ((M.obj j).toBaseChange_d φ.hom z).symm.trans
        ((congrArg ((M.obj j).toBaseChange φ.hom) hz.2).trans (map_zero _))⟩
    obtain ⟨r', hr', hdr', hb'⟩ := (hv n).1 _ hz'
    obtain ⟨r, hr, rfl⟩ := hpre hr'
    refine ⟨r, hr, hφ.1 ((φ.hom.map_d r).trans (hdr'.trans (map_zero _).symm)),
      mem_boundaries_of_level M j ?_⟩
    refine Eq.mpr (congrArg (· ∈ (levelModule M j).boundaries n) ?_) hb'
    exact (map_sub ((M.obj j).toBaseChange φ.hom) _ z).trans (congrArg (· - _) (hsmul r v.1))
  · obtain ⟨y, hy, ey⟩ := AddSubgroup.mem_map.1 hb
    obtain ⟨b', hb', eb⟩ := (hv n).2 (φ.hom.toAlgHom r) (φ.hom.map_mem hr)
      ((φ.hom.map_d r).symm.trans ((congrArg φ.hom.toAlgHom hd).trans (map_zero _)))
      (AddSubgroup.mem_map.2 ⟨(M.obj j).toBaseChange φ.hom y, (M.obj j).toBaseChange_mem _ hy,
        ((M.obj j).toBaseChange_d φ.hom y).symm.trans
          ((congrArg ((M.obj j).toBaseChange φ.hom) ey).trans (hsmul r v.1))⟩)
    obtain ⟨b, hb, rfl⟩ := hpre hb'
    exact ⟨b, hb, hφ.1 ((φ.hom.map_d b).trans eb)⟩

end Level

variable {k : Type u} [CommRing k] [Algebra ℚ k]

omit [Algebra ℚ k] in
/-- A cycle lifts the class of a semifree algebra. -/
abbrev LiftsClass (p : (semifreeClasses k).Elements) (a : zeroCycles p.1.1) : Prop :=
  ((CommAlgCat.toReduction k).app _).hom (RanContractible.cycleClass p.1 a) = p.2

variable {e : (Prestack.QCoh (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}) _⦋0⦌}

/-- **The frames of an exponential crystal.** -/
theorem IsExponentialDModule.exists_frames (he : IsExponentialDModule e) :
    ∃ s : ∀ (p : (semifreeClasses k).Elements) (a : zeroCycles p.1.1) (_ : LiftsClass p a),
        (classesPair e p).module.toDGModule.cycles 0,
      (∀ (p : (semifreeClasses k).Elements) (a : zeroCycles p.1.1) (ha : LiftsClass p a),
        IsFrame (R := (classesPair e p).alg.1) (classesPair e p).module.toDGModule (s p a ha)) ∧
      (∀ (p : (semifreeClasses k).Elements) (a b : zeroCycles p.1.1) (ha : LiftsClass p a)
        (hb : LiftsClass p b), IsNilpotent (CommDGAlgCat.toZeroHomology p.1.1 (b - a)) →
        (QuotientAddGroup.mk (s p b hb) : (classesPair e p).module.toDGModule.homology 0) =
          nilpotentExp (k := k) (CommDGAlgCat.toZeroHomology p.1.1 (b - a)) •
            (QuotientAddGroup.mk (s p a ha) :
              (classesPair e p).module.toDGModule.homology 0)) ∧
      ∀ {p q : (semifreeClasses k).Elements} (f : p ⟶ q) (a : zeroCycles p.1.1)
        (ha : LiftsClass p a) (hb : LiftsClass q (zeroCyclesMap (underlyingAlgMap f.val) a)),
        classesPush e f (QuotientAddGroup.mk (s p a ha)) = QuotientAddGroup.mk (s q _ hb) := by
  obtain ⟨s, hs, hc⟩ := he
  have hcond : ∀ (p : (semifreeClasses k).Elements) (a : zeroCycles p.1.1), LiftsClass p a →
      reducedClass ((linePoints k).app (op ⦋0⦌) (nerveEquiv.symm p))
        (tupleCycle e ((linePoints k).app (op ⦋0⦌) (nerveEquiv.symm p))
          (tupleOf_classesFamily e p) a) =
      ClassicalPrestack.affineLine.coord k
        ((((linePoints k).app (op ⦋0⦌) (nerveEquiv.symm p)).1.1.1.1 :
          ComposableArrows (ClassicalPrestack.affineLine k).obj 0).obj 0) := fun p a ha =>
    (reducedClass_linePoints p a).trans ha
  let v : ∀ (p : (semifreeClasses k).Elements) (a : zeroCycles p.1.1) (_ : LiftsClass p a),
      (levelModule (classesPair e p).tuple (0 : Fin 1)).cycles 0 := fun p a ha =>
    s _ (classesPair e p).tuple (tupleOf_classesFamily e p) (0 : Fin 1) ⟨a, hcond p a ha⟩
  choose t ht using fun p a ha =>
    surjective_levelCycle (classesPair e p).tuple (0 : Fin 1) (v p a ha)
  refine ⟨t, fun p a ha => isFrame_of_levelCycle (classesPair e p).tuple (0 : Fin 1) ?_,
    fun p a b ha hb hn => mk_eq_smul_of_levelCycle (classesPair e p).tuple (0 : Fin 1) ?_,
    fun {p q} f a ha hb => ?_⟩
  · rw [ht]
    exact (hs _ _ (tupleOf_classesFamily e p) (0 : Fin 1)).1 _
  · rw [ht, ht]
    refine ((hs _ _ (tupleOf_classesFamily e p) (0 : Fin 1)).2 ⟨a, hcond p a ha⟩
      ⟨b, hcond p b hb⟩ hn).trans ?_
    exact congrArg (· • _)
      (map_nilpotentExp (zeroHomologyMap (levelConstants (classesPair e p).tuple)) hn).symm
  · have key : ∀ {y y' : (Prestack.dgPoints (ClassicalPrestack.affineLine k).deRham :
        SSet.{u + 1}) _⦋0⦌} (_ : (linePoints k).app (op ⦋0⦌) (nerveEquiv.symm p) = y)
        (_ : (linePoints k).app (op ⦋0⦌) (nerveEquiv.symm q) = y') {S : (moduleFamily k) _⦋1⦌}
        (_ : SemifreePair.edge (classesEdge e f) = S)
        (_ : ∀ (hM : tupleOf ((Prestack.sectionMap _ e).app _ y) = tupleOf ((moduleFamily k).δ 1 S))
          (hM' : tupleOf ((Prestack.sectionMap _ e).app _ y') = tupleOf ((moduleFamily k).δ 0 S))
          (i : Fin (tupleOf ((moduleFamily k).δ 1 S)).index.card)
          (j : Fin (tupleOf ((moduleFamily k).δ 0 S)).index.card),
          (moduleEdgeMap S).indexHom i = some j →
          ∀ a b, ((degreeZeroCycles (k := k)).map
                ((constIncl (tupleOf ((moduleFamily k).δ 0 S)).alg.1).app (op ⦋0⦌))).hom b.1 =
              ((degreeZeroCycles (k := k)).map (moduleEdgeMap S).algHom).hom
                (((degreeZeroCycles (k := k)).map
                  ((constIncl (tupleOf ((moduleFamily k).δ 1 S)).alg.1).app (op ⦋0⦌))).hom a.1) →
            ((moduleEdgeMap S).maps j).single i 0 (s y _ hM i a).1 (s y _ hM i a).2.1 -
                (s y' _ hM' j b).1 ∈
              (levelModule (tupleOf ((moduleFamily k).δ 0 S)) j).boundaries 0),
        classesPush e f (QuotientAddGroup.mk (t p a ha)) = QuotientAddGroup.mk (t q _ hb) := by
      rintro _ _ rfl rfl _ rfl h
      have hg := SemifreePair.moduleEdgeMap_edge (classesEdge e f)
      have hi : (moduleEdgeMap (SemifreePair.edge (classesEdge e f))).indexHom (0 : Fin 1) =
          some (0 : Fin 1) := by
        rw [hg, tupleExtension_indexHom]
        rfl
      have h' := h (tupleOf_classesFamily e p) (tupleOf_classesFamily e q) (0 : Fin 1) (0 : Fin 1)
        hi ⟨a, hcond p a ha⟩ ⟨_, hcond q _ hb⟩ ?_
      · have e₁ : ∀ w : (levelModule (classesPair e p).tuple (0 : Fin 1)).cycles 0,
            levelCycle (classesPair e p).tuple (0 : Fin 1) (t p a ha) = w →
            ((moduleEdgeMap (SemifreePair.edge (classesEdge e f))).maps (0 : Fin 1)).single
                (0 : Fin 1) 0 w.1 w.2.1 =
              (levelCycle (classesPair e q).tuple (0 : Fin 1)
                (pushCycle (classesEdge e f) (t p a ha))).1 := by
          rintro _ rfl
          rw [hg]
          exact single_moduleEdgeMap_levelCycle (classesEdge e f) (t p a ha)
        rw [classesPush_mk]
        refine (DGModule.mk_eq_mk_iff_sub_mem _ _ _).2
          (mem_boundaries_of_level (classesPair e q).tuple (0 : Fin 1) ?_)
        refine Eq.mpr (congrArg (· ∈ (levelModule (classesPair e q).tuple (0 : Fin 1)).boundaries 0)
          ?_) h'
        refine (map_sub ((classesPair e q).module.toBaseChange _) _ _).trans ?_
        exact congrArg₂ (· - ·) (e₁ _ (ht p a ha)).symm (congrArg Subtype.val (ht q _ hb))
      · have h₁ : ((moduleEdgeMap (SemifreePair.edge (classesEdge e f))).algHom :
            (tensorForms p.1.1).obj (op ⦋0⦌) ⟶ (tensorForms q.1.1).obj (op ⦋0⦌)) =
            formsMap (underlyingAlgMap f.val) (op ⦋0⦌) := by
          rw [hg, tupleExtension_algHom]
          exact congrArg (formsMap · (op ⦋0⦌)) (algMap_classesEdge e f)
        refine Subtype.ext ?_
        refine Eq.trans ?_ (congrArg (fun h : (tensorForms p.1.1).obj (op ⦋0⦌) ⟶
          (tensorForms q.1.1).obj (op ⦋0⦌) => h.hom.toAlgHom
            (((constIncl p.1.1).app (op ⦋0⦌)).hom.toAlgHom a.1)) h₁).symm
        exact congrArg (fun h => h.hom.toAlgHom a.1)
          (constIncl_formsMap (underlyingAlgMap f.val) (op ⦋0⦌))
    let ε := (linePoints k).app (op ⦋1⦌) (ComposableArrows.mk₁ f)
    have hp : (linePoints k).app (op ⦋0⦌) (nerveEquiv.symm p) =
        (Prestack.dgPoints (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}).δ 1 ε :=
      (congrArg ((linePoints k).app _) (ComposableArrows.ext₀ rfl :
        nerveEquiv.symm p = (nerve _).δ 1 (ComposableArrows.mk₁ f))).trans
          (SSet.δ_naturality_apply (linePoints k) 1 _)
    have hq : (linePoints k).app (op ⦋0⦌) (nerveEquiv.symm q) =
        (Prestack.dgPoints (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}).δ 0 ε :=
      (congrArg ((linePoints k).app _) (ComposableArrows.ext₀ rfl :
        nerveEquiv.symm q = (nerve _).δ 0 (ComposableArrows.mk₁ f))).trans
          (SSet.δ_naturality_apply (linePoints k) 0 _)
    exact key hp hq (edge_classesEdge e f) (hc ε)

end LanglandsStatement

end
