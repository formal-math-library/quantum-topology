import Canon.Other.Proofs.Lemmas.KnotPolynomial.JonesSpecialValues
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.TautologicalChains
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.ScalarMaps
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.ThirdMove
import Canon.Other.Proofs.Lemmas.LinkHomology.TotalHomology

/-!
# Disoriented homology is Khovanov homology

Where labellings of circles name seamless discs without ambiguity, Khovanov chains are the
disoriented chains, by a comparison with the formal bracket: the discs have the degree of the
labels, so bidegrees, cocycles, coboundaries and homology correspond. A map induced by a unit
times the lift of a formal map is that unit times the formal map's.

## Main definitions

* `ClarkMorrisonWalker.FormalComparison.homologyEquiv`.

## Main results

* `ClarkMorrisonWalker.FormalComparison.homologyEquiv_mk`;
* `ClarkMorrisonWalker.FormalComparison.apply_homologyEquiv_of_homotopy`.
-/

noncomputable section

open CategoryTheory

namespace Canon.ClarkMorrisonWalker

open BarNatan LinkHomology DisorientedSurface UnorientedVirtualTangleDiagram
open VirtualTangleDiagram (ofLinkDiagram)

variable {R : Type} [CommRing R] {ω : Rˣ}

/-- A surface without seams has the degree of its cobordism. -/
theorem degree_plainSurface {S T : DisorientedSmoothing} [IsEmpty S.Mark] [IsEmpty T.Mark]
    (f : Cobordism (Smoothing.ofCircles S.Circle) (Smoothing.ofCircles T.Circle)) :
    (plainSurface f).degree = f.degree := by
  have hdeg : ((plainSurface f).regions.map ComponentData.degree).sum =
      4 * (f.components.map ComponentData.degree).sum := by
    simp only [plainSurface, Multiset.map_map]
    exact Multiset.sum_map_mul_left (s := f.components) (a := (4 : ℤ))
  have hdots : ((plainSurface f).regions.map ComponentData.dots).sum =
      (f.components.map ComponentData.dots).sum := by
    simp only [plainSurface, Multiset.map_map]
    rfl
  rw [DisorientedSurface.degree, DisorientedSurface.eulerChar, hdeg, hdots, Cobordism.degree]
  omega

/-- A degree part keeps the combinations of its degree and kills those of another. -/
theorem degreePart_eq_ite {S T : DisorientedSmoothing} {n m : ℤ}
    {P : ((DisorientedLocalCob.of S : DottedSurfaceCob R ω) ⟶ DisorientedLocalCob.of T) →ₗ[R]
      ((DisorientedLocalCob.of S : DottedSurfaceCob R ω) ⟶ DisorientedLocalCob.of T)}
    (hP : ∀ Y : DisorientedSurface S T, P (DisorientedLocalCob.ofSurface Y) =
      if Y.degree = n then DisorientedLocalCob.ofSurface Y else 0)
    {x : (DisorientedLocalCob.of S : DottedSurfaceCob R ω) ⟶ DisorientedLocalCob.of T}
    (hx : x ∈ Submodule.span R
      {z | ∃ f : DisorientedSurface S T, f.degree = m ∧ z = DisorientedLocalCob.ofSurface f}) :
    P x = if m = n then x else 0 := by
  induction hx using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, ha, hb]; split_ifs <;> simp
  | smul c a _ ha => rw [map_smul, ha]; split_ifs <;> simp
  | mem z hz =>
    obtain ⟨f, hf, rfl⟩ := hz
    rw [hP, hf]

namespace FormalComparison

variable {D D' : LinkDiagram} {hD : (ofLinkDiagram D).IsPlanar}
  {hD' : (ofLinkDiagram D').IsPlanar}
  (κ : FormalComparison (plainFunctor R ω) hD) (κ' : FormalComparison (plainFunctor R ω) hD')

/-- The discs of a labelling at a state, carried over, have the degree of the labels. -/
theorem plainDiscs_single_comp_mem (B : Finset (Fin D.numCrossings))
    (l : (stateSmoothing hD B).Circle → KhovanovLabel) :
    plainDiscs R ω (stateSmoothing hD B).Circle (Pi.single l 1) ≫ dottedMap (κ.iso B).hom ∈
      Submodule.span R {z | ∃ f : DisorientedSurface DisorientedSmoothing.empty
        (disorientedSmoothing D B),
          f.degree = ∑ c, (l c).degree ∧ z = DisorientedLocalCob.ofSurface f} := by
  refine comp_toDotted_mem (k := ∑ c, (l c).degree) (n := 0) (add_zero _) ?_ (κ.hom_mem B)
  rw [plainDiscs_single]
  exact Submodule.subset_span ⟨_, (degree_plainSurface (S := DisorientedSmoothing.empty)
    (T := DisorientedSmoothing.ofCircles (stateSmoothing hD B).Circle) _).trans
      (degree_labelledDiscs _), rfl⟩

/-- The chain at a state is the combination of the discs of its labellings. -/
theorem chainsOfLabels_apply_eq_sum (r : ℤ) (v : KhovanovGenerator D.toUnorientedDiagram → R)
    (B : StateLayer D r) :
    κ.chainsOfLabels r v B = ∑ l, stateLabels hD B.1 v l •
      (plainDiscs R ω (stateSmoothing hD B.1).Circle (Pi.single l 1) ≫
        dottedMap (κ.iso B.1).hom) := by
  rw [chainsOfLabels_apply]
  conv_lhs => rw [← (Pi.basisFun R _).sum_repr (stateLabels hD B.1 v)]
  refine (congrArg (· ≫ dottedMap (κ.iso B.1).hom) (map_sum _ _ _)).trans
    ((Preadditive.sum_comp _ _ _).trans (Finset.sum_congr rfl fun l _ => ?_))
  rw [Pi.basisFun_repr, Pi.basisFun_apply]
  exact (congrArg (· ≫ dottedMap (κ.iso B.1).hom) (map_smul _ _ _)).trans
    (Linear.smul_comp _ _ _ _ _ _)

/-- The labels of a generator have the quantum degree less the shift of the state. -/
theorem sum_degree_codeLabels (B : Finset (Fin D.numCrossings))
    (x : D.Circle B → KhovanovLabel) :
    ∑ c, (codeLabels hD B x c).degree =
      (⟨B, x⟩ : KhovanovGenerator D.toUnorientedDiagram).quantumDegree - stateShift D B := by
  have h : ∑ c, (codeLabels hD B x c).degree = ∑ C, (x C).degree := by
    rw [← Equiv.sum_comp (closedCircleEquiv hD B)]
    refine Finset.sum_congr rfl fun C _ => congrArg KhovanovLabel.degree ?_
    exact congrArg x ((closedCircleEquiv hD B).symm_apply_apply C)
  have hn := D.numPositive_add_numNegative
  rw [h, stateShift_eq_card]
  show _ = (∑ C, (x C).degree) + (B.card : ℤ) + D.numPositive - 2 * D.numNegative - _
  omega

/-- Khovanov chains of a bidegree go to disoriented chains of it. -/
theorem chainsOfLabels_mem_khDegree {r j : ℤ} {v : KhovanovGenerator D.toUnorientedDiagram → R}
    (hv : v ∈ khovanovChains R D r j) : κ.chainsOfLabels r v ∈ khDegree R ω D r j := by
  rw [mem_khDegree_iff]
  intro B
  rw [chainsOfLabels_apply_eq_sum]
  refine sum_mem fun l _ => ?_
  obtain ⟨x, rfl⟩ := (codeLabels hD B.1).surjective l
  by_cases hx : (⟨B.1, x⟩ : KhovanovGenerator D.toUnorientedDiagram).quantumDegree = j
  · refine Submodule.smul_mem _ _ ?_
    have := κ.plainDiscs_single_comp_mem B.1 (codeLabels hD B.1 x)
    rwa [sum_degree_codeLabels, hx] at this
  · have h0 : stateLabels hD B.1 v (codeLabels hD B.1 x) = 0 := by
      show (-1 : R) ^ B.1.card.choose 2 * v ⟨B.1, (codeLabels hD B.1).symm _⟩ = 0
      rw [Equiv.symm_apply_apply, hv _ fun h => hx h.2, mul_zero]
    rw [h0, zero_smul]
    exact zero_mem _

variable (hinj : ∀ (C : Type) [Fintype C] [DecidableEq C], Function.Injective
  (plainHom (S := DisorientedSmoothing.empty) (T := DisorientedSmoothing.ofCircles C) R ω))

include hinj

/-- Where seamless discs are unambiguous, labellings are all chains at a state. -/
theorem bijective_plainDiscs_comp (B : Finset (Fin D.numCrossings)) :
    Function.Bijective fun w => plainDiscs R ω (stateSmoothing hD B).Circle w ≫
      dottedMap (κ.iso B).hom := by
  let g := plainHom (S := DisorientedSmoothing.empty)
    (T := DisorientedSmoothing.ofCircles (stateSmoothing hD B).Circle) R ω
  have hg : Function.Bijective g := ⟨hinj _, plainHom_surjective R ω _ _⟩
  have hd : Function.Bijective (plainDiscs R ω (stateSmoothing hD B).Circle) :=
    (hg.comp
      (discEquiv R (LocalCob.mk (Smoothing.ofCircles (stateSmoothing hD B).Circle))).bijective :)
  exact (((UndottedDisorientedCob.toDotted R ω).mapIso (κ.iso B)).homToEquiv.bijective).comp hd

/-- Chains of one height are determined by their image. -/
theorem injOn_chainsOfLabels {r : ℤ} {v w : KhovanovGenerator D.toUnorientedDiagram → R}
    (hv : v ∈ totalChains R D r) (hw : w ∈ totalChains R D r)
    (h : κ.chainsOfLabels r v = κ.chainsOfLabels r w) : v = w := by
  funext g
  by_cases hg : g.homologicalDegree = r
  · have hB := congrFun ((κ.bijective_plainDiscs_comp hinj g.state).1
      (congrFun h ⟨g.state, hg⟩)) (codeLabels hD g.state g.label)
    change (-1 : R) ^ g.state.card.choose 2 * v ⟨g.state, (codeLabels hD g.state).symm _⟩ =
      (-1 : R) ^ g.state.card.choose 2 * w ⟨g.state, (codeLabels hD g.state).symm _⟩ at hB
    rw [Equiv.symm_apply_apply] at hB
    exact ((isUnit_one.neg).pow _).mul_left_cancel hB
  · rw [hv g hg, hw g hg]

/-- Disoriented chains of a height come from Khovanov chains of it. -/
theorem exists_chainsOfLabels_eq {r : ℤ} (z : KhChains R ω D r) :
    ∃ v ∈ totalChains R D r, κ.chainsOfLabels r v = z := by
  classical
  choose w hw using fun B : StateLayer D r => (κ.bijective_plainDiscs_comp hinj B.1).2 (z B)
  refine ⟨fun g => if h : g.homologicalDegree = r then
      (-1 : R) ^ g.state.card.choose 2 * w ⟨g.state, h⟩ (codeLabels hD g.state g.label) else 0,
    fun g hg => dif_neg hg, funext fun B => ?_⟩
  refine Eq.trans ?_ (hw B)
  refine congrArg (fun u => plainDiscs R ω _ u ≫ dottedMap (κ.iso B.1).hom) (funext fun l => ?_)
  obtain ⟨B, rfl⟩ := B
  show (-1 : R) ^ B.card.choose 2 * dite _ _ _ = _
  refine (congrArg (_ * ·) (dif_pos (show (⟨B, (codeLabels hD B).symm l⟩ :
    KhovanovGenerator D.toUnorientedDiagram).homologicalDegree = _ from rfl))).trans ?_
  rw [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  exact congrArg (w _) ((codeLabels hD B).apply_symm_apply l)

/-- The chains of a bidegree correspond. -/
theorem map_khovanovChains (r j : ℤ) :
    (khovanovChains R D r j).map (κ.chainsOfLabels r) = khDegree R ω D r j := by
  classical
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun v hv => κ.chainsOfLabels_mem_khDegree hv)
    fun z hz => ?_
  obtain ⟨v, hv, rfl⟩ := κ.exists_chainsOfLabels_eq hinj z
  let v' : KhovanovGenerator D.toUnorientedDiagram → R := fun g =>
    if g.quantumDegree = j then v g else 0
  refine ⟨v', fun g hg => ?_, ?_⟩
  · by_cases hj : g.quantumDegree = j
    · simp only [v', if_pos hj]
      exact hv g fun h => hg ⟨h, hj⟩
    · simp only [v', if_neg hj]
  funext B
  obtain ⟨P, hP⟩ := exists_degreePart (R := R) (ω := ω) DisorientedSmoothing.empty
    (disorientedSmoothing D B.1) (j - stateShift D B.1)
  have hB := degreePart_eq_ite hP (mem_khDegree_iff.1 hz B)
  rw [if_pos rfl] at hB
  refine Eq.trans ?_ hB
  rw [chainsOfLabels_apply_eq_sum, chainsOfLabels_apply_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_smul, degreePart_eq_ite hP (κ.plainDiscs_single_comp_mem B.1 l)]
  obtain ⟨x, rfl⟩ := (codeLabels hD B.1).surjective l
  show ((-1 : R) ^ B.1.card.choose 2 * v' ⟨B.1, (codeLabels hD B.1).symm (codeLabels hD B.1 x)⟩) •
      _ = ((-1 : R) ^ B.1.card.choose 2 * v ⟨B.1, (codeLabels hD B.1).symm
        (codeLabels hD B.1 x)⟩) • _
  rw [Equiv.symm_apply_apply, sum_degree_codeLabels]
  by_cases hx : (⟨B.1, x⟩ : KhovanovGenerator D.toUnorientedDiagram).quantumDegree = j
  · rw [if_pos (by rw [hx])]
    simp only [v', if_pos hx]
  · rw [if_neg fun e => hx (sub_left_injective e), smul_zero]
    simp only [v', if_neg hx, mul_zero, zero_smul]

variable (hP : D.IsPlanar) (r j : ℤ)

/-- The map of cocycles of a bidegree. -/
def cyclesMap : khovanovCycles R D r j →ₗ[R] khCycles R ω D r j :=
  (κ.chainsOfLabels r).restrict fun v hv => ⟨κ.chainsOfLabels_mem_khDegree hv.1, by
    show khDifferential R ω D r (r + 1) _ = 0
    rw [κ.khDifferential_chainsOfLabels hP rfl, show khovanovDifferential R D v = 0 from hv.2,
      map_zero]⟩

include hP

/-- Cocycles of a bidegree correspond. -/
theorem bijective_cyclesMap : Function.Bijective (κ.cyclesMap hP r j) := by
  refine ⟨fun v w h => Subtype.ext (κ.injOn_chainsOfLabels hinj
    (khovanovChains_le_totalChains r j v.2.1) (khovanovChains_le_totalChains r j w.2.1)
      (congrArg Subtype.val h)), fun z => ?_⟩
  obtain ⟨v, hv, hvz⟩ := (κ.map_khovanovChains hinj r j).ge z.2.1
  refine ⟨⟨v, hv, ?_⟩, Subtype.ext hvz⟩
  refine κ.injOn_chainsOfLabels hinj (khovanovChains_le_totalChains (r + 1) j
    (map_khovanovChains_le R hP r j ⟨v, hv, rfl⟩)) (zero_mem _) ?_
  rw [← κ.khDifferential_chainsOfLabels hP rfl, hvz, map_zero]
  exact z.2.2

/-- Coboundaries of a bidegree correspond. -/
theorem map_cyclesMap_boundaries :
    ((khovanovBoundaries R D r j).comap (khovanovCycles R D r j).subtype).map
      (κ.cyclesMap hP r j) = khBoundaries R ω D r j := by
  ext z
  constructor
  · rintro ⟨v, ⟨a, ha, hav⟩, rfl⟩
    refine ⟨κ.chainsOfLabels (r - 1) a, κ.chainsOfLabels_mem_khDegree ha, ?_⟩
    rw [κ.khDifferential_chainsOfLabels hP (sub_add_cancel r 1), hav]
    rfl
  · rintro ⟨y, hy, hyz⟩
    obtain ⟨v, rfl⟩ := (κ.bijective_cyclesMap hinj hP r j).2 z
    obtain ⟨a, ha, rfl⟩ := (κ.map_khovanovChains hinj (r - 1) j).ge hy
    refine ⟨v, ⟨a, ha, κ.injOn_chainsOfLabels hinj ?_
      (khovanovChains_le_totalChains r j v.2.1) ?_⟩, rfl⟩
    · have := khovanovChains_le_totalChains (r - 1 + 1) j
        (map_khovanovChains_le R hP (r - 1) j ⟨a, ha, rfl⟩)
      rwa [sub_add_cancel] at this
    · rw [← κ.khDifferential_chainsOfLabels hP (sub_add_cancel r 1)]
      exact hyz

omit hP in
/-- Khovanov homology is disoriented homology, in each bidegree. -/
def homologyEquiv : khovanovHomology R D r j ≃ₗ[R] KhHomology R ω D r j :=
  Submodule.Quotient.equiv _ _ (LinearEquiv.ofBijective _ (κ.bijective_cyclesMap hinj hP r j))
    (κ.map_cyclesMap_boundaries hinj hP r j)

/-- The class of a cocycle goes to the class of its chain. -/
theorem homologyEquiv_mk (v : khovanovCycles R D r j) :
    κ.homologyEquiv hinj hP r j (Submodule.Quotient.mk v) =
      khHomologyClass (κ.cyclesMap hP r j v) :=
  rfl

variable {r j} (hP' : D'.IsPlanar) {h : IsSquareZero R ω D} {h' : IsSquareZero R ω D'} {d : ℤ}
  {φ : disorientedComplex D h ⟶ disorientedComplex D' h'}
  {ψ : (ofLinkDiagram D).bracket ℤ hD ⟶ (ofLinkDiagram D').bracket ℤ hD'} {u : R}

/-- A map induced by a multiple of the lift of a formal map over the integers, up to homotopy, is
that multiple of the formal map's on Khovanov homology. -/
theorem apply_homologyEquiv_of_homotopy (hedge : HasHomogeneousEdges R ω D')
    (hψ : IsHomogeneous (κ.lift κ' (h := h) (h' := h')
      (VirtualTangleDiagram.changeRingHom (Int.castRingHom R) ψ)) d)
    (H : Homotopy φ (κ.lift κ' (VirtualTangleDiagram.changeRingHom (Int.castRingHom R) ψ) ≫
      scalarMap h' u))
    {θ : ∀ r j j', KhHomology R ω D r j →ₗ[R] KhHomology R ω D' r j'} (hθ : IsInducedMap φ d θ)
    (v : khovanovCycles R D r j) :
    ∃ w : khovanovCycles R D' r (j + d), w.1 = formalChains R ψ v.1 ∧
      θ r j (j + d) (κ.homologyEquiv hinj hP r j (Submodule.Quotient.mk v)) =
        u • κ'.homologyEquiv hinj hP' r (j + d) (Submodule.Quotient.mk w) := by
  let L := κ.lift κ' (h := h) (h' := h')
    (VirtualTangleDiagram.changeRingHom (Int.castRingHom R) ψ)
  obtain ⟨θ', hθ'⟩ := exists_isInducedMap (hψ.comp_scalarMap u)
  obtain rfl := hθ.eq_of_homotopy hedge H hθ'
  obtain ⟨z, hz, e⟩ := (hθ' r j).1 (κ.cyclesMap hP r j v)
  have hL : khChainsMap L r (κ.chainsOfLabels r v.1) =
      κ'.chainsOfLabels r (formalChains R ψ v.1) :=
    κ.khChainsMap_lift_chainsOfLabels κ' ψ r v.1
  obtain ⟨w, hw⟩ := (κ'.bijective_cyclesMap hinj hP' r (j + d)).2
    ⟨khChainsMap L r (κ.chainsOfLabels r v.1),
      khChainsMap_mem_khCycles L hψ (κ.cyclesMap hP r j v).2⟩
  have htot : formalChains R ψ v.1 ∈ totalChains R D' r := fun g hg => by
    show ∑ g₀, (familyCoeff (chainFamily ψ) g₀ g : R) * v.1 g₀ = 0
    refine Finset.sum_eq_zero fun g₀ _ => ?_
    by_cases h₀ : g₀.homologicalDegree = r
    · rw [familyCoeff_eq_zero _ (chainFamily_of_ne ψ fun e => hg (e.symm.trans h₀)), Int.cast_zero,
        zero_mul]
    · rw [khovanovChains_le_totalChains r j v.2.1 g₀ h₀, mul_zero]
  have hwv : w.1 = formalChains R ψ v.1 := κ'.injOn_chainsOfLabels hinj
    (khovanovChains_le_totalChains r (j + d) w.2.1) htot ((congrArg Subtype.val hw).trans hL)
  refine ⟨w, hwv, ?_⟩
  rw [homologyEquiv_mk, homologyEquiv_mk, e, ← map_smul]
  refine congrArg _ (Subtype.ext ?_)
  rw [hz]
  show khChainsMap (L ≫ scalarMap h' u) r (κ.chainsOfLabels r v.1) =
    u • κ'.chainsOfLabels r w.1
  rw [hwv, ← hL]
  funext C
  refine (khAct_apply _ _ C).trans (Eq.trans ?_
    ((congrArg (u • ·) (khAct_apply _ _ C)).trans Finset.smul_sum).symm)
  refine Finset.sum_congr rfl fun B _ => ?_
  exact (congrArg (_ ≫ ·) ((congrArg dottedMap (f_comp_scalarMap L u r B C)).trans
    (dottedMap_smul u _))).trans (Linear.comp_smul _ _ _ _ _ _)

end FormalComparison

end Canon.ClarkMorrisonWalker

end
