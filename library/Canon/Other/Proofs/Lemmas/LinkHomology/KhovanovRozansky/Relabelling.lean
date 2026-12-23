import Canon.Other.Proofs.LinkHomology.KhovanovRozansky.TangleComplex
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.MarkedLinkDiagram
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.RowOperations
import Batteries.Data.List.Perm

/-!
# Relabelling a marked diagram

A relabelling renumbers the crossings, the marks and the markless circles of a marked diagram so
that the variables at the crossings and, up to order, the arcs correspond. It gives an
isomorphism of the complexes: on the resolution with wide edges at `s` it relabels the rows and
multiplies by the sign with which the renumbering reorders `s`, which absorbs the signs of the
cube.
-/

noncomputable section

open CategoryTheory

namespace Canon.LinkHomology.KhovanovRozansky

open MatrixFactorization

namespace Marking

open MvPolynomial

variable {b : ℕ} {D D' : VirtualTangleDiagram b}

/-- A renumbering of crossings, marks and markless circles that carries the variables at the
crossings and the arcs of one marked diagram to those of another. -/
structure Relabelling (μ : Marking D) (μ' : Marking D') where
  /-- The crossings. -/
  crossing : Fin D.numCrossings ≃ Fin D'.numCrossings
  /-- The internal marks. -/
  mark : μ.InternalMark ≃ μ'.InternalMark
  /-- The circles without marks. -/
  circle : μ.MarklessCircle ≃ μ'.MarklessCircle
  isPositive_crossing : ∀ c, D'.isPositive (crossing c) = D.isPositive c
  cornerVariable_crossing : ∀ c k,
    μ'.cornerVariable (crossing c) k = rename mark (μ.cornerVariable c k)
  arcs_perm : (μ.arcs.map (Prod.map (rename mark) (rename mark))).Perm μ'.arcs

namespace Relabelling

variable {μ : Marking D} {μ' : Marking D'} (R : Relabelling μ μ')

/-- The matching of the arcs. -/
def arc : Fin μ.arcs.length ≃ Fin μ'.arcs.length :=
  letI := Classical.decEq (μ'.Ring × μ'.Ring)
  (finCongr (List.length_map (f := Prod.map (rename R.mark) (rename R.mark))
    (as := μ.arcs)).symm).trans
    (Equiv.ofBijective R.arcs_perm.idxBij
      ⟨R.arcs_perm.idxBij_injective, R.arcs_perm.idxBij_surjective⟩)

lemma get_arc (r : Fin μ.arcs.length) :
    μ'.arcs.get (R.arc r) = Prod.map (rename R.mark) (rename R.mark) (μ.arcs.get r) := by
  let _ := Classical.decEq (μ'.Ring × μ'.Ring)
  simp only [arc, Equiv.trans_apply, List.get_eq_getElem]
  refine (R.arcs_perm.getElem_idxBij_eq_getElem _).trans ?_
  simp

/-- The matching of the rows. -/
def rowEquiv : Fin μ.numRows ≃ Fin μ'.numRows :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr
    (finProdFinEquiv.symm.trans ((R.crossing.prodCongr (Equiv.refl _)).trans finProdFinEquiv))
    R.arc).trans finSumFinEquiv)

lemma rowEquiv_natAdd (r : Fin μ.arcs.length) :
    R.rowEquiv (Fin.natAdd (D.numCrossings * 2) r) = Fin.natAdd _ (R.arc r) := by
  simp [rowEquiv]

lemma rowEquiv_row (c : Fin D.numCrossings) (t : Fin 2) :
    R.rowEquiv (PairMap.row c t) = PairMap.row (R.crossing c) t := by
  simp [rowEquiv, PairMap.row]

/-- The resolution that corresponds to a resolution. -/
abbrev state (s : Finset (Fin D.numCrossings)) : Finset (Fin D'.numCrossings) :=
  s.map R.crossing.toEmbedding

variable (n : ℕ) (s : Finset (Fin D.numCrossings))

lemma first_rowEquiv (r : Fin μ.numRows) :
    μ'.first n (R.state s) (R.rowEquiv r) = rename R.mark (μ.first n s r) := by
  induction r using Fin.addCases with
  | left q =>
    obtain ⟨⟨c, t⟩, rfl⟩ := finProdFinEquiv.surjective q
    rw [show Fin.castAdd μ.arcs.length (finProdFinEquiv (c, t)) = PairMap.row c t from rfl,
      rowEquiv_row, first_row, first_row]
    simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply, R.cornerVariable_crossing]
    exact (map_crossingFirst (rename R.mark : μ.Ring →ₐ[_] μ'.Ring).toRingHom n
      (x := μ.cornerVariable c) (fun _ => rfl) t).symm
  | right q =>
    rw [rowEquiv_natAdd]
    simp only [first, Fin.append_right, get_arc, Prod.map_fst, Prod.map_snd]
    exact (map_arcPolynomial (rename R.mark : μ.Ring →ₐ[_] μ'.Ring).toRingHom n _ _).symm

lemma second_rowEquiv (r : Fin μ.numRows) :
    μ'.second (R.state s) (R.rowEquiv r) = rename R.mark (μ.second s r) := by
  induction r using Fin.addCases with
  | left q =>
    obtain ⟨⟨c, t⟩, rfl⟩ := finProdFinEquiv.surjective q
    rw [show Fin.castAdd μ.arcs.length (finProdFinEquiv (c, t)) = PairMap.row c t from rfl,
      rowEquiv_row, second_row, second_row]
    simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply, R.cornerVariable_crossing]
    exact (map_crossingSecond (rename R.mark : μ.Ring →ₐ[_] μ'.Ring).toRingHom
      (x := μ.cornerVariable c) (fun _ => rfl) t).symm
  | right q =>
    rw [rowEquiv_natAdd]
    simp only [second, Fin.append_right, get_arc, Prod.map_fst, Prod.map_snd, map_sub]

lemma rowDegree_rowEquiv (r : Fin μ.numRows) :
    μ'.rowDegree n (R.state s) (R.rowEquiv r) = μ.rowDegree n s r := by
  induction r using Fin.addCases with
  | left q =>
    obtain ⟨⟨c, t⟩, rfl⟩ := finProdFinEquiv.surjective q
    rw [show Fin.castAdd μ.arcs.length (finProdFinEquiv (c, t)) = PairMap.row c t from rfl,
      rowEquiv_row, rowDegree_row, rowDegree_row]
    simp
  | right q =>
    rw [rowEquiv_natAdd]
    simp [rowDegree]

lemma height_state : height D' (R.state s) = height D s := by
  simp [height, Finset.sum_map, R.isPositive_crossing]

lemma quantumShift_state : quantumShift D' n (R.state s) = quantumShift D n s := by
  unfold quantumShift
  rw [← R.crossing.sum_comp]
  simp [R.isPositive_crossing]

/-- The matching of the summands in one homological degree. -/
def summandEquiv (i : ℤ) : μ.Summand n i ≃ μ'.Summand n i :=
  Equiv.prodCongr
    (R.crossing.finsetCongr.subtypeEquiv fun s => by
      rw [show R.crossing.finsetCongr s = R.state s from rfl, R.height_state])
    (Equiv.arrowCongr R.circle (Equiv.refl _))

variable {ε : Fin b → Bool} (hε : D.isInward = ε) (hε' : D'.isInward = ε)

/-- The isomorphism on one summand. -/
def summandIso {i : ℤ} (x : μ.Summand n i) (y : μ'.Summand n i)
    (h : R.summandEquiv n i x = y) : μ.summand n hε i x ≅ μ'.summand n hε' i y :=
  signedIso (orderUnit R.crossing x.1.1) <| koszulRelabelIso R.mark R.rowEquiv
    (fun r => by
      subst h
      exact R.first_rowEquiv n x.1.1 r)
    (fun r => by
      subst h
      exact R.second_rowEquiv x.1.1 r)
    (fun r => by
      subst h
      exact R.rowDegree_rowEquiv n x.1.1 r)
    (by rw [Fintype.card_congr R.circle])
    (by
      subst h
      have hc : μ'.circleDegree n (R.summandEquiv n i x).2 = μ.circleDegree n x.2 := by
        simp only [circleDegree]
        rw [← R.circle.sum_comp]
        simp [summandEquiv]
      have hs : (R.summandEquiv n i x).1.1 = R.state x.1.1 := rfl
      rw [hc, hs, Finset.card_map, R.quantumShift_state])

/-- The isomorphism of the terms of the complexes. -/
def chainsIso (i : ℤ) : μ.chains n hε i ≅ μ'.chains n hε' i :=
  piReindex _ _ (R.summandEquiv n i) fun y =>
    R.summandIso n hε hε' _ y ((R.summandEquiv n i).apply_symm_apply y)

lemma chainsIso_hom_apply (i : ℤ) (v : (μ.chains n hε i).Carrier) (x : μ.Summand n i)
    (y : μ'.Summand n i) (h : R.summandEquiv n i x = y) :
    (R.chainsIso n hε hε' i).hom.1 v y = (orderUnit R.crossing x.1.1 : ℤ) •
      (relabel (renameEquiv (MvPolynomial (Fin b) ℚ) R.mark) R.rowEquiv
        (v x : Finset (Fin μ.numRows) → μ.Ring) : Finset (Fin μ'.numRows) → μ'.Ring) := by
  obtain rfl : x = (R.summandEquiv n i).symm y := by rw [← h, Equiv.symm_apply_apply]
  rfl

lemma edgeSign_eq_koszulSign {b : ℕ} (E : VirtualTangleDiagram b)
    (t : Finset (Fin E.numCrossings)) (c : Fin E.numCrossings) :
    edgeSign E t c = koszulSign t c := by
  simp [edgeSign, koszulSign]

lemma neighbourMap_state (c : Fin D.numCrossings) (v : Finset (Fin μ.numRows) → μ.Ring) :
    μ'.neighbourMap n (R.state s) (R.crossing c)
        (relabel (renameEquiv (MvPolynomial (Fin b) ℚ) R.mark) R.rowEquiv v) =
      relabel (renameEquiv (MvPolynomial (Fin b) ℚ) R.mark) R.rowEquiv
        (μ.neighbourMap n s c v) := by
  refine PairMap.map_relabel (renameEquiv (MvPolynomial (Fin b) ℚ) R.mark) R.rowEquiv_row c
    (fun p => ?_) v
  simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply, R.cornerVariable_crossing]
  ext i j
  by_cases hc : c ∈ s
  · rw [if_pos hc, if_pos hc]
    fin_cases p <;> fin_cases i <;> fin_cases j <;> simp [chiZero, map_crossCoeff]
  · rw [if_neg hc, if_neg hc]
    fin_cases p <;> fin_cases i <;> fin_cases j <;> simp [chiOne, map_crossCoeff]

/-- The two paths round the square of an edge of the cube and the relabelling agree. -/
lemma edge_comm (i : ℤ) (v : (μ.chains n hε i).Carrier) (x : μ.Summand n (i + 1))
    (c : Fin D.numCrossings) (h : EndsAt D x.1.1 c)
    (hy : height D' (symmDiff (R.state x.1.1) {R.crossing c}) = i) :
    edgeSign D' (R.state x.1.1) (R.crossing c) •
        μ'.neighbourMap n (R.state x.1.1) (R.crossing c)
          ((R.chainsIso n hε hε' i).hom.1 v
            (⟨symmDiff (R.state x.1.1) {R.crossing c}, hy⟩,
              (R.summandEquiv n (i + 1) x).2) : Finset (Fin μ'.numRows) → μ'.Ring) =
      (orderUnit R.crossing x.1.1 : ℤ) •
        relabel (renameEquiv (MvPolynomial (Fin b) ℚ) R.mark) R.rowEquiv
          (edgeSign D x.1.1 c • (μ.neighbourMap n x.1.1 c
            (v (⟨symmDiff x.1.1 {c}, by linarith [height_symmDiff h, x.1.2]⟩, x.2)) :
              Finset (Fin μ.numRows) → μ.Ring)) := by
  let x' : μ.Summand n i :=
    (⟨symmDiff x.1.1 {c}, by linarith [height_symmDiff h, x.1.2]⟩, x.2)
  have hx : R.summandEquiv n i x' = (⟨symmDiff (R.state x.1.1) {R.crossing c}, hy⟩,
      (R.summandEquiv n (i + 1) x).2) :=
    Prod.ext (Subtype.ext (symmDiff_map R.crossing x.1.1 c).symm) rfl
  rw [R.chainsIso_hom_apply n hε hε' i v x' _ hx, map_zsmul, map_zsmul, smul_smul, smul_smul]
  refine congrArg₂ (fun (u : ℤ) (g : Finset (Fin μ'.numRows) → μ'.Ring) => u • g) ?_
    (R.neighbourMap_state n x.1.1 c (v x'))
  simp only [edgeSign_eq_koszulSign, orderUnit, IsUnit.unit_spec]
  exact orderSign_symmDiff R.crossing x.1.1 c

lemma cubeDifferential_comm (i : ℤ) :
    (R.chainsIso n hε hε' i).hom ≫ μ'.cubeDifferential n hε' i =
      μ.cubeDifferential n hε i ≫ (R.chainsIso n hε hε' (i + 1)).hom := by
  refine MatrixFactorization.hom_ext (LinearMap.ext fun v => funext fun y => ?_)
  obtain ⟨x, rfl⟩ := (R.summandEquiv n (i + 1)).surjective y
  show μ'.cubeMap n hε' i ((R.chainsIso n hε hε' i).hom.1 v) (R.summandEquiv n (i + 1) x) =
    (R.chainsIso n hε hε' (i + 1)).hom.1 (μ.cubeMap n hε i v) (R.summandEquiv n (i + 1) x)
  rw [R.chainsIso_hom_apply n hε hε' (i + 1) _ x _ rfl, cubeMap_apply, cubeMap_apply]
  refine Eq.trans ?_ (((congrArg _ (map_sum _ _ _)).trans Finset.smul_sum).symm)
  refine (R.crossing.sum_comp fun c => _).symm.trans (Finset.sum_congr rfl fun c _ => ?_)
  have hstate : (R.summandEquiv n (i + 1) x).1.1 = R.state x.1.1 := rfl
  have hends : EndsAt D' (R.state x.1.1) (R.crossing c) ↔ EndsAt D x.1.1 c := by
    simp [EndsAt, R.isPositive_crossing]
  by_cases h : EndsAt D x.1.1 c
  · refine (dif_pos (hends.2 h)).trans (Eq.trans ?_ (congrArg
      (fun g : Finset (Fin μ.numRows) → μ.Ring =>
        (orderUnit R.crossing x.1.1 : ℤ) •
          relabel (renameEquiv (MvPolynomial (Fin b) ℚ) R.mark) R.rowEquiv g) (dif_pos h)).symm)
    exact R.edge_comm n hε hε' i v x c h _
  · refine (dif_neg fun h' => h (hends.1 h')).trans (Eq.trans ?_ (congrArg
      (fun g : Finset (Fin μ.numRows) → μ.Ring =>
        (orderUnit R.crossing x.1.1 : ℤ) •
          relabel (renameEquiv (MvPolynomial (Fin b) ℚ) R.mark) R.rowEquiv g) (dif_neg h)).symm)
    exact ((congrArg ((orderUnit R.crossing x.1.1 : ℤ) • ·)
      (map_zero (relabel (renameEquiv (MvPolynomial (Fin b) ℚ) R.mark) R.rowEquiv))).trans
        (smul_zero _)).symm

/-- The isomorphism of the terms in `hmf_w`. -/
def chainsObjIso (i : ℤ) : μ.chainsObj n hε i ≅ μ'.chainsObj n hε' i :=
  (finiteCohomology n (boundaryPotential n ε)).isoMk
    ((CategoryTheory.Quotient.functor _).mapIso (R.chainsIso n hε hε' i))

/-- The isomorphism of the cubes. -/
def cubeComplexIso : μ.cubeComplex n hε ≅ μ'.cubeComplex n hε' :=
  HomologicalComplex.Hom.isoOfComponents (R.chainsObjIso n hε hε') fun i j hij => by
    obtain rfl : i + 1 = j := hij
    simp only [cubeComplex, CochainComplex.of_d]
    apply ObjectProperty.hom_ext
    rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom]
    refine ((CategoryTheory.Quotient.functor _).map_comp _ _).symm.trans ?_
    rw [R.cubeDifferential_comm n hε hε' i]
    exact (CategoryTheory.Quotient.functor _).map_comp _ _

/-- Relabelling does not change `C(D)`. -/
def tangleComplexIso : μ.tangleComplex n hε ≅ μ'.tangleComplex n hε' :=
  (HomotopyCategory.quotient _ _).mapIso (R.cubeComplexIso n hε hε')

end Relabelling

end Marking

end Canon.LinkHomology.KhovanovRozansky
