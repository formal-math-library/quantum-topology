import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.FibreInstance.JetField
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.FibreInstance.MovedEmbedding
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.IntegrateSection

/-!
# An embedded product over a whole Iwahori cell

On the chart of `t^l` a polynomial field of jets takes each point of a cell of translates `h t^l`
back to `t^l`. The points it takes into the open of slice data round `t^l` form an open containing
the cell, closed in the affine chart, so a principal one contains it. Over that affine open the
embedded product of the data moved by the field is open in pairs: a product both for twisted pairs
and for twisted products of Satake modules.

## Main results

* `SatakeTheory.exists_cellChart`: the open, with the field and the slice data.
* `SatakeTheory.exists_cellEmbedding`: the embedded product over a coordinate subspace.
* `SatakeTheory.exists_coordinateLocus_iwahori`: an Iwahori cell as such a subspace.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry HopfAlgebra DerivedGeometry ClassicalLanglands
  LanglandsStatement LanglandsStatement.MatrixRealisation
  SatakePackage.LanglandsStatement.MatrixRealisation LanglandsSatake SatakePackage.LanglandsSatake

open AlgebraicGeometry (LoopGroup ArcGroup JetAlgebra)

open scoped TensorProduct

namespace SatakePackage.SatakeTheory

open SatakePackage

attribute [local instance] zariskiTopologyPoints MatrixRealisation.smooth_latticeAmbient smooth_prod

/-- An open of an affine scheme holding a closed subset holds a principal one holding it. -/
theorem exists_basicOpen_between {R : Type u} [CommRing R] {C : Set (PrimeSpectrum R)}
    (hC : IsClosed C) {U : Set (PrimeSpectrum R)} (hU : IsOpen U) (h : C ⊆ U) :
    ∃ g : R, C ⊆ PrimeSpectrum.basicOpen g ∧ (PrimeSpectrum.basicOpen g : Set _) ⊆ U := by
  obtain ⟨I, rfl⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal C).1 hC
  obtain ⟨J, hJ⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal Uᶜ).1 hU.isClosed_compl
  have htop : I ⊔ J = ⊤ := by
    rw [← PrimeSpectrum.zeroLocus_empty_iff_eq_top, PrimeSpectrum.zeroLocus_sup, ← hJ]
    exact Set.eq_empty_of_forall_notMem fun x hx => hx.2 (h hx.1)
  obtain ⟨i, hi, g, hg, hig⟩ := Submodule.mem_sup.1 (htop.ge (Submodule.mem_top (x := (1 : R))))
  refine ⟨g, fun x hx hgx => x.asIdeal.ne_top_iff_one.1 x.isPrime.ne_top ?_, fun x hx => ?_⟩
  · rw [← hig]
    exact add_mem ((PrimeSpectrum.mem_zeroLocus _ _).1 hx hi) hgx
  · by_contra hxU
    exact hx ((PrimeSpectrum.mem_zeroLocus _ _).1 (hJ.le hxU) hg)

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] {ρ : MatrixRealisation k H} (hG : IsReductive k H)
  {P : BorelTorus k H X} (Fw : ∀ j, FDComod.WeightFrame P.torus (ρ.coeff j)) {l : X →+ ℤ}
  {M N : ℕ} (hbN : ρ.IsBounded N (P.loopPoint l)) {σ : Type*}
  (φ : MvPolynomial σ k ≃ₐ[k]
    MvPolynomial (Σ j, LatticeSlot Fw l (M + N) j × OtherSlot Fw l (M + N) j) k)
  (T : Set σ)
  (hloop : ∀ z ∈ coordinateLocus Fw l (M + N) φ T,
    IsClosed ({z} : Set (ρ.latticeAmbient (M + N) k).left) → ∃ h : ArcGroup k H k,
      (P.loopPoint l)⁻¹ * ArcGroup.toLoopGroup k H k h * P.loopPoint l ∈ ρ.negativeLoops ∧
      (P.loopPoint l)⁻¹ * ArcGroup.toLoopGroup k H k h⁻¹ * P.loopPoint l ∈ ρ.negativeLoops ∧
      z = ρ.loopClosedPoint (M + N) (ArcGroup.toLoopGroup k H k h * P.loopPoint l))

include hG hbN hloop in
/-- **An affine open holding the cell, moved by jets into the open of slice data.** -/
theorem exists_cellChart :
    ∃ (R₀ : Type u) (_ : CommRing R₀) (_ : Algebra k R₀) (_ : Algebra.Smooth k R₀)
      (_ : Algebra.Smooth k (R₀ ⊗[k] JetAlgebra k H (2 * M))) (D : SliceData ρ M (M + N) R₀)
      (u₀ : parameterSpace (k := k) R₀ ⟶ ρ.latticeAmbient (M + N) k) (_ : IsOpenImmersion u₀.left)
      (S : Type u) (_ : CommRing S) (_ : Algebra k S) (_ : Algebra.Smooth k S)
      (_ : PreconnectedSpace (parameterSpace (k := k) S).left)
      (u : parameterSpace (k := k) S ⟶ ρ.latticeAmbient (M + N) k) (_ : IsOpenImmersion u.left)
      (Φ : parameterSpace (k := k) S ⟶ parameterSpace (k := k) R₀)
      (Ψ : parameterSpace (k := k) S ⟶ baseOver k (JetAlgebra k H (2 * (M + N)))),
      D.jetPointHom.left ≫ (graphLattice ρ M (M + N)).left =
        Spec.map (CommRingCat.ofHom (algebraMap R₀ (R₀ ⊗[k] JetAlgebra k H (2 * M)))) ≫
          u₀.left ∧
      (∃ hsub : Set.range D.jetPointHom.left ⊆
          Set.range ((graphLattice ρ M (M + N)).left ⁻¹ᵁ u₀.left.opensRange).ι,
        IsClosedImmersion (IsOpenImmersion.lift _ D.jetPointHom.left hsub)) ∧
      loopGraphLocus ρ M N ∩ (graphLattice ρ M (M + N)).left ⁻¹' Set.range u₀.left =
        D.jetPointHom.left '' (Spec.map (CommRingCat.ofHom
          (algebraMap R₀ (R₀ ⊗[k] JetAlgebra k H (2 * M)))) ⁻¹'
            (u₀.left ⁻¹' closure (ρ.loopClosedPoint (M + N) '' {g | ρ.IsBounded N g}))) ∧
      prod.lift (Ψ ≫ translationGraph ρ (fun j => ρ.jetMatrix j (M + N))
        fun j => ρ.jetMatrix_rightInverse j (M + N)) (Φ ≫ u₀) ≫ graphAct ρ (M + N) (M + N) = u ∧
      coordinateLocus Fw l (M + N) φ T ⊆ Set.range u.left := by
  classical
  have : Algebra.Smooth k H := hG.1
  have hb : ρ.IsBounded (M + N) (P.loopPoint l) := hbN.mono (Nat.le_add_left N M)
  -- the slice data round the translation
  obtain ⟨R₀, _, _, D, u₀', hu₀, hgu, huhom, ⟨hpq, hclosed⟩, hlocus⟩ :=
    exists_torsorChart_image ρ hG P (M := M) hbN
  let u₀ : parameterSpace (k := k) R₀ ⟶ ρ.latticeAmbient (M + N) k := Over.homMk u₀' huhom
  have : IsOpenImmersion u₀.left := hu₀
  have hR : Smooth (Spec.map (CommRingCat.ofHom (algebraMap k R₀))) := by
    rw [← huhom]
    infer_instance
  have hRs : Algebra.Smooth k R₀ :=
    RingHom.smooth_algebraMap.1 ((HasRingHomProperty.Spec_iff (P := @Smooth.{u})).1 hR)
  have : Algebra.Smooth k (JetAlgebra k H (2 * M)) := JetAlgebra.smooth k H (2 * M)
  have : Algebra.Smooth k (R₀ ⊗[k] JetAlgebra k H (2 * M)) :=
    Algebra.Smooth.comp k R₀ (R₀ ⊗[k] JetAlgebra k H (2 * M))
  -- the chart and the field
  obtain ⟨ψ, hψ⟩ := exists_jetField Fw φ T hb hloop
  let R := MvPolynomial (Grassmannian.ProductVariables (cellColumns Fw l (M + N))) k
  let τ : MvPolynomial (Σ j, LatticeSlot Fw l (M + N) j × OtherSlot Fw l (M + N) j) k →ₐ[k] R :=
    MvPolynomial.rename (cellVariables Fw l (M + N)).symm
  let c : parameterSpace (k := k) R ⟶ ρ.latticeAmbient (M + N) k :=
    Over.homMk (ρ.frameChart (M + N) k (cellColumns_injective Fw l (M + N)) (cellFrame Fw (M + N)))
      (ρ.frameChart_hom (M + N) k _ _)
  have : IsOpenImmersion c.left :=
    inferInstanceAs (IsOpenImmersion (ρ.frameChart (M + N) k _ _))
  let Ψ₀ : parameterSpace (k := k) R ⟶ baseOver k (JetAlgebra k H (2 * (M + N))) :=
    Over.homMk (Spec.map (CommRingCat.ofHom (τ.comp ψ).toRingHom)) (by
      refine (Spec.map_comp _ _).symm.trans ?_
      exact congrArg (fun r => Spec.map (CommRingCat.ofHom r)) (τ.comp ψ).comp_algebraMap)
  let C := fun j => ρ.jetMatrix j (M + N)
  let hC : ∀ j, ∃ E, C j * E = 1 := fun j => ρ.jetMatrix_rightInverse j (M + N)
  choose E hE using id hC
  have hE' : ∀ j, E j * C j = 1 := fun j => mul_eq_one_comm.1 (hE j)
  have hEi : ∀ j, ∃ T, E j * T = 1 := fun j => ⟨C j, hE' j⟩
  let Φ₀ : parameterSpace (k := k) R ⟶ ρ.latticeAmbient (M + N) k :=
    prod.lift (Ψ₀ ≫ translationGraph ρ E hEi) c ≫ graphAct ρ (M + N) (M + N)
  -- the cell is moved to the translation
  let V : Set (parameterSpace (k := k) R).left := c.left ⁻¹' coordinateLocus Fw l (M + N) φ T
  have hVc : IsClosed V := by
    have hu : c.left ⁻¹' (cellOpen Fw l (M + N) : Set (ρ.latticeAmbient (M + N) k).left) =
        Set.univ := Set.eq_univ_of_forall fun x => ⟨x, rfl⟩
    simp only [V, coordinateLocus, Set.preimage_sdiff, hu]
    rw [← Set.compl_eq_univ_sdiff]
    exact ((isOpen_biUnion fun _ _ => TopologicalSpace.Opens.isOpen _).preimage
      c.left.continuous).isClosed_compl
  let U₀ : Set (parameterSpace (k := k) R).left := Φ₀.left ⁻¹' Set.range u₀.left
  have hU₀ : IsOpen U₀ := u₀.left.opensRange.isOpen.preimage Φ₀.left.continuous
  have : Algebra.Smooth k R := {}
  have : Smooth (parameterSpace (k := k) R).hom := (smoothSeparated_baseOver (k := k) R).1
  have : JacobsonSpace (parameterSpace (k := k) R).left :=
    LocallyOfFiniteType.jacobsonSpace (parameterSpace (k := k) R).hom
  have hVU : V ⊆ U₀ := by
    refine hVc.isLocallyClosed.subset_of_closedPoints hU₀.isLocallyClosed fun x hx => ?_
    obtain ⟨q, rfl⟩ : ∃ q : baseOver k k ⟶ parameterSpace (k := k) R,
        q.left (IsLocalRing.closedPoint k) = x :=
      ⟨Over.homMk (pointOfClosedPoint (parameterSpace (k := k) R).hom x hx.2) (by
        refine (pointOfClosedPoint_comp (parameterSpace (k := k) R).hom x hx.2).trans ?_
        simp), pointOfClosedPoint_apply (parameterSpace (k := k) R).hom x hx.2 _⟩
    have hcl : IsClosed ({(q ≫ c).left (IsLocalRing.closedPoint k)} :
        Set (ρ.latticeAmbient (M + N) k).left) := closedPoint_mem_closedPoints (q ≫ c)
    obtain ⟨y, hy⟩ := exists_eq_cellChartPoint Fw l (M + N) hcl ⟨_, rfl⟩
    obtain ⟨h, hh, hjet⟩ := hψ y (hy ▸ hx.1)
    let y' : Grassmannian.ProductVariables (cellColumns Fw l (M + N)) → k :=
      y ∘ cellVariables Fw l (M + N)
    have hid : ∀ {Y : Over (Spec (CommRingCat.of k))} (q : baseOver k k ⟶ Y),
        q.left ≫ Y.hom = 𝟙 _ := fun q => (Over.w q).trans
      ((congrArg (fun r : k →+* k => Spec.map (CommRingCat.ofHom r))
        Algebra.algebraMap_self).trans (Spec.map_id _))
    have hq : q.left = Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (R := k) y').toRingHom) := by
      refine ext_of_apply_closedPoint_eq (parameterSpace (k := k) R).hom (hid q) ?_ ?_
      · refine (Spec.map_comp _ _).symm.trans ?_
        refine (congrArg Spec.map ?_).trans (Spec.map_id _)
        exact CommRingCat.hom_ext (MvPolynomial.aeval (R := k) y').comp_algebraMap
      · refine c.left.isOpenEmbedding.injective (hy.trans ?_)
        rw [cellChartPoint, ← ρ.aeval_closedPoint]
        rfl
    have hjet' : q ≫ Ψ₀ = arcJetPoint h (2 * (M + N)) := by
      refine Over.OverMorphism.ext ?_
      change q.left ≫ Spec.map _ = Spec.map _
      rw [hq, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← hjet]
      refine congrArg (fun r => Spec.map (CommRingCat.ofHom r)) (RingHom.ext fun f => ?_)
      change MvPolynomial.aeval y' (τ (ψ f)) = MvPolynomial.aeval y (ψ f)
      rw [MvPolynomial.aeval_rename]
      exact congrArg (fun g => MvPolynomial.aeval g (ψ f))
        (funext fun i => congrArg y ((cellVariables Fw l (M + N)).apply_symm_apply i))
    have hpt : q ≫ c = ρ.loopPoint (M + N) (ArcGroup.toLoopGroup k H k h * P.loopPoint l) :=
      Over.OverMorphism.ext (ext_of_apply_closedPoint_eq (ρ.latticeAmbient (M + N) k).hom
        (hid _) (hid _) (hy.trans hh))
    have hact : prod.lift ((q ≫ Ψ₀) ≫ translationGraph ρ C hC)
        (ρ.loopPoint (M + N) (P.loopPoint l)) ≫ graphAct ρ (M + N) (M + N) = q ≫ c := by
      rw [hpt, hjet']
      exact (congrArg (fun G => prod.lift G (ρ.loopPoint (M + N) (P.loopPoint l)) ≫
        graphAct ρ (M + N) (M + N)) (jetPoint_jetGraph h)).trans
          (graphPoint_loopPoint_graphAct ρ (N := 0) _ hb)
    have hval : q ≫ Φ₀ = ρ.loopPoint (M + N) (P.loopPoint l) := by
      rw [prod.comp_lift_assoc, ← Category.assoc q Ψ₀, ← hact]
      exact lift_graphAct_cancel ρ (M + N) hC hEi hE (q ≫ Ψ₀) _
    change (q ≫ Φ₀).left (IsLocalRing.closedPoint k) ∈ Set.range u₀.left
    rw [hval]
    exact hgu
  obtain ⟨g, hgV, hgU⟩ := exists_basicOpen_between hVc hU₀ hVU
  -- the principal open
  let S := Localization.Away g
  let ι : parameterSpace (k := k) S ⟶ parameterSpace (k := k) R :=
    Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap R S))) (by
      refine (Spec.map_comp _ _).symm.trans ?_
      exact congrArg (fun r => Spec.map (CommRingCat.ofHom r))
        (IsScalarTower.algebraMap_eq k R S).symm)
  have : IsOpenImmersion ι.left := IsOpenImmersion.of_isLocalization g
  have hι : Set.range ι.left = (PrimeSpectrum.basicOpen g : Set (PrimeSpectrum R)) :=
    PrimeSpectrum.localization_away_comap_range S g
  let u := ι ≫ c
  have : IsOpenImmersion u.left := inferInstanceAs (IsOpenImmersion (ι.left ≫ c.left))
  have hSs : Smooth (Spec.map (CommRingCat.ofHom (algebraMap k S))) := by
    change Smooth (parameterSpace (k := k) S).hom
    rw [← Over.w u]
    infer_instance
  have : Algebra.Smooth k S :=
    RingHom.smooth_algebraMap.1 ((HasRingHomProperty.Spec_iff (P := @Smooth.{u})).1 hSs)
  have hconn : PreconnectedSpace (parameterSpace (k := k) S).left := by
    refine preconnectedSpace_iff_univ.2
      (ι.left.isOpenEmbedding.isInducing.isPreconnected_image.1 ?_)
    rw [Set.image_univ, hι]
    exact ((PreirreducibleSpace.isPreirreducible_univ (X := PrimeSpectrum R)).open_subset
      (PrimeSpectrum.basicOpen g).isOpen (Set.subset_univ _)).isPreconnected
  have hrange : Set.range (ι ≫ Φ₀).left ⊆ Set.range u₀.left := by
    rintro _ ⟨s, rfl⟩
    exact hgU (hι.le ⟨s, rfl⟩)
  let Φ : parameterSpace (k := k) S ⟶ parameterSpace (k := k) R₀ :=
    Over.homMk (IsOpenImmersion.lift u₀.left (ι ≫ Φ₀).left hrange)
      ((congrArg (_ ≫ ·) (Over.w u₀).symm).trans
        ((IsOpenImmersion.lift_fac_assoc u₀.left _ hrange _).trans (Over.w (ι ≫ Φ₀))))
  have hΦ : Φ ≫ u₀ = ι ≫ Φ₀ := Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ hrange)
  refine ⟨R₀, inferInstance, inferInstance, hRs, inferInstance, D, u₀, inferInstance, S,
    inferInstance, inferInstance, inferInstance, hconn, u, inferInstance, Φ, ι ≫ Ψ₀, hpq,
    ⟨_, hclosed⟩, hlocus, ?_, fun z hz => ?_⟩
  · rw [hΦ, Category.assoc, ← prod.comp_lift_assoc]
    exact congrArg (ι ≫ ·) (lift_graphAct_cancel ρ (M + N) hEi hC hE' Ψ₀ c)
  · obtain ⟨x, rfl⟩ : z ∈ Set.range c.left := hz.1
    obtain ⟨s, hs⟩ := hι.ge (hgV hz)
    exact ⟨s, congrArg c.left hs⟩

include hG hbN hloop in
/-- **An embedded product over the cell**: open in pairs, over an affine open holding the cell, a
product for twisted pairs and for twisted products of Satake modules. -/
theorem exists_cellEmbedding :
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra k S) (_ : Algebra.Smooth k S)
      (_ : Smooth (parameterSpace (k := k) S).hom)
      (_ : PreconnectedSpace (parameterSpace (k := k) S).left)
      (u : parameterSpace (k := k) S ⟶ ρ.latticeAmbient (M + N) k) (_ : IsOpenImmersion u.left)
      (e : ρ.latticeAmbient M k ⟶ ρ.latticeAmbient (M + N) k) (_ : IsClosedImmersion e.left)
      (j : parameterSpace (k := k) S ⨯ ρ.latticeAmbient (M + N) k ⟶
        ρ.latticeAmbient (M + N) k ⨯ ρ.latticeAmbient (M + N) k) (_ : IsOpenImmersion j.left),
      coordinateLocus Fw l (M + N) φ T ⊆ Set.range u.left ∧
      j ≫ prod.fst = prod.fst ≫ u ∧
      Set.range j.left = (prod.fst : ρ.latticeAmbient (M + N) k ⨯ ρ.latticeAmbient (M + N) k ⟶
        _).left ⁻¹' Set.range u.left ∧
      (∀ (C : Set (ρ.latticeAmbient (M + N) k).left) (D₀ : Set (ρ.latticeAmbient M k).left)
          (K : Set (ρ.latticeAmbient (M + N) k ⨯ ρ.latticeAmbient (M + N) k).left),
        IsLocallyClosed C → C ⊆ closure (ρ.loopClosedPoint (M + N) '' {g | ρ.IsBounded N g}) →
        IsClosed D₀ → D₀ ⊆ closure (ρ.loopClosedPoint M '' {g | ρ.IsBounded M g}) → IsClosed K →
        (∀ y : LoopGroup k H k, ρ.IsBounded N y → ρ.loopClosedPoint (M + N) y ∈ C →
          ∀ x : baseOver k k ⟶ ρ.latticeAmbient (M + N) k ⨯ ρ.latticeAmbient (M + N) k,
            x ≫ prod.fst = ρ.loopPoint (M + N) y →
            (x.left (IsLocalRing.closedPoint k) ∈ K ↔
              ∃ h : LoopGroup k H k, ρ.IsBounded M h ∧ ρ.loopClosedPoint M h ∈ D₀ ∧
                x = prod.lift (ρ.loopPoint (M + N) y) (ρ.loopPoint (M + N) (y * h)))) →
        j.left ⁻¹' ((prod.fst : ρ.latticeAmbient (M + N) k ⨯ ρ.latticeAmbient (M + N) k ⟶
            _).left ⁻¹' C ∩ K) =
          (prod.fst : parameterSpace (k := k) S ⨯ ρ.latticeAmbient (M + N) k ⟶ _).left ⁻¹'
              (u.left ⁻¹' C) ∩
            (prod.snd : parameterSpace (k := k) S ⨯ ρ.latticeAmbient (M + N) k ⟶ _).left ⁻¹'
              (e.left '' D₀)) ∧
      ∀ (A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient (M + N) k)))
          (B : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient M k))),
        ρ.IsSatakeModule P (M + N) A → IsZeroOn A
          ⟨(closure (ρ.loopClosedPoint (M + N) '' {g | ρ.IsBounded N g}))ᶜ,
            isClosed_closure.isOpen_compl⟩ →
        ρ.IsSatakeModule P M B →
        Nonempty ((restrictDModules j).obj (((twistedProduct ρ M (M + N)).obj A).obj B) ≅
          ((externalProduct (parameterSpace (k := k) S) (ρ.latticeAmbient (M + N) k)).obj
            ((restrictDModules u).obj A)).obj ((pushforwardDModule e).obj B)) := by
  obtain ⟨R₀, _, _, _, _, D, u₀, _, S, hS₁, hS₂, hS₃, hconn, u, hu, Φ, Ψ, hq, ⟨hsub, hclosed⟩,
    hlocus, hmove, hC⟩ := exists_cellChart hG Fw hbN φ T hloop
  have hS : Smooth (parameterSpace (k := k) S).hom := (smoothSeparated_baseOver (k := k) S).1
  have he := isClosedImmersion_constantGraft D
  have hj := isOpenImmersion_movedEmbedding D u₀ u Φ Ψ hmove
  refine ⟨S, hS₁, hS₂, hS₃, hS, hconn, u, hu, constantGraft D, he, movedEmbedding D u₀ Φ Ψ, hj, hC,
    movedEmbedding_fst D u₀ u Φ Ψ hmove, range_movedEmbedding D u₀ u Φ Ψ hmove,
    fun C D₀ K hC hCN hD₀ hD₀M hK hpts => ?_, fun A B hA hA₀ hB => ?_⟩
  · exact preimage_movedEmbedding_twistedPairs ρ hG P D u₀ u Φ Ψ hmove hq hlocus hC hCN hD₀ hD₀M
      hK hpts
  · exact nonempty_restrict_movedEmbedding_twistedProduct_iso ρ hG P D u₀ u Φ Ψ hmove hq hlocus
      hsub hclosed hA hA₀ hB

omit hbN hloop in
include hG in
/-- **The Iwahori cell of `t^l` is a coordinate subspace of translates `h t^l`.** -/
theorem exists_coordinateLocus_iwahori {ι : Type u} [Finite ι]
    (D : CellDatum k H ι X (X →+ ℤ)) (F : RootDecomposition P.torus D.P) (b : D.P.Base)
    [D.P.IsReduced] (hev : ∀ x l, D.P.toLinearMap x l = l x) (htor : D.torus = P.torus)
    (hroot : D.root = F.rootCurve) {L : ℕ} (hb : ρ.IsBounded L (P.loopPoint l))
    {C : Set (ρ.latticeAmbient L k).left} (hC : IsLocallyClosed C)
    (hcl : C ∩ closedPoints (ρ.latticeAmbient L k).left = ρ.levelPoints L
      (loopQuotientPoint k H (CommAlgCat.of k k) '' (D.iwahoriDatum b).cell l)) :
    ∃ (d p : ℕ) (φ : MvPolynomial (Fin d ⊕ Fin p) k ≃ₐ[k]
        MvPolynomial (Σ j, LatticeSlot Fw l L j × OtherSlot Fw l L j) k)
      (T : Set (Fin d ⊕ Fin p)), C ⊆ coordinateLocus Fw l L φ T ∧
      ∀ z ∈ coordinateLocus Fw l L φ T, IsClosed ({z} : Set (ρ.latticeAmbient L k).left) →
        ∃ h : ArcGroup k H k,
          (P.loopPoint l)⁻¹ * ArcGroup.toLoopGroup k H k h * P.loopPoint l ∈ ρ.negativeLoops ∧
          (P.loopPoint l)⁻¹ * ArcGroup.toLoopGroup k H k h⁻¹ * P.loopPoint l ∈ ρ.negativeLoops ∧
          z = ρ.loopClosedPoint L (ArcGroup.toLoopGroup k H k h * P.loopPoint l) := by
  have : Algebra.Smooth k H := hG.1
  obtain ⟨d, p, r, φ, -, hrange, hsep, -, h0, hσ, hz, h1⟩ := exists_rootSlice Fw l L D b F hb
  have heq := coordinateLocus_inter_closedPoints_eq Fw l L D F b hev r φ hroot hrange hsep h0 hσ
    hz h1 hG htor hb
  rw [image_cell_eq_image_iwahori P hev htor] at hcl
  have := LanglandsStatement.jacobsonSpace_latticeAmbient ρ (N := L)
  refine ⟨d, p, φ, cellEquations D b r, hC.subset_of_closedPoints
    (isLocallyClosed_coordinateLocus Fw l L φ _) fun z hz => ?_,
    fun z hz hzc => exists_arc_of_mem_levelPoints P ρ hev htor hb (heq.le ⟨hz, hzc⟩)⟩
  exact (heq.ge (hcl.le hz)).1

end SatakePackage.SatakeTheory

end
