import Canon.Other.Proofs.Complexity.Basic
import Canon.Other.Proofs.Lemmas.Complexity.ExteriorProgram.Correct
import Canon.Other.Proofs.Lemmas.Complexity.LayoutProgram.Correct
import Canon.Other.Proofs.Lemmas.Complexity.NormalDisc.Correct
import Canon.Other.Proofs.Lemmas.Complexity.Program.Decoder

/-!
# A verifier for problems decided by vertex discs of layouts

A certificate consists of a layout and of a certificate of a vertex disc in the grid exterior of
its lattice polygon. So a problem on planar knot codes is in NP as soon as, for every valid layout,
its positive instances are the codes with such a disc.

## Main results

* `Canon.Complexity.mem_NP_of_layoutDiscs`.
-/

-- the instances on nested products of the vertices need a longer search
set_option synthInstance.maxSize 500

namespace Canon.Complexity

open IsPolyTimeFun UnorientedDiagram

/-- A layout and a certificate of a vertex disc. -/
abbrev LayoutDiscCertificate : Type := LayoutTable × NormalDisc.Certificate GridPoint

/-- The number of crossings in the code of a diagram. -/
def crossingsIn (x : Word) : ℕ := crossingsOf (splitWords ⟨pairSnd x.bits⟩).length

/-- The table of partners in the code of a diagram. -/
def partnersIn (x : Word) : List ℕ := partnerPlaces (splitWords ⟨pairSnd x.bits⟩)

/-- The crossings and partners of a string with tables of a layout. -/
def layoutInput (x : Word) (t : LayoutTable) : LayoutTable.Input :=
  (crossingsIn x, partnersIn x, t)

/-- The tetrahedra of the exterior of the polygon of tables. -/
def layoutTets (d : LayoutTable.Input) : List (NormalDisc.Tet GridPoint) :=
  ExteriorList.tets (LayoutTable.polygon d) (2 * LayoutTable.span d)

/-- The test of a string with a certificate. -/
def acceptsLayoutDisc (x : Word) (y : LayoutDiscCertificate) : Bool :=
  isPlanarKnotCode x && (decide (crossingsIn x = 0) || (LayoutTable.isValid (layoutInput x y.1) &&
    NormalDisc.check (layoutTets (layoutInput x y.1))
      (ExteriorList.meridians (LayoutTable.polygon (layoutInput x y.1))) y.2))

theorem isPolyTimeFun_items :
    IsPolyTimeFun fun x : Word => splitWords ⟨pairSnd x.bits⟩ :=
  isPolyTimeFun_splitWords.comp (of_code (f := fun w : Word => (⟨pairSnd w.bits⟩ : Word))
    programComputable_pairSnd fun _ => rfl)

theorem isPolyTimeFun_crossingsOf : IsPolyTimeFun crossingsOf :=
  (IsPolyTimeFun.id.listRange.filter (p := fun (m : ℕ) i => decide (4 * i < m))
    (((const 4).mul IsPolyTimeFun.id.snd).decideLt IsPolyTimeFun.id.fst)).listLength

theorem isPolyTimeFun_crossingsIn : IsPolyTimeFun crossingsIn :=
  isPolyTimeFun_crossingsOf.comp isPolyTimeFun_items.listLength

theorem isPolyTimeFun_partnersIn : IsPolyTimeFun partnersIn :=
  (IsPolyTimeFun.id.map (g := fun (items : List Word) x =>
      placeOf (slotTable (crossingsOf items.length)) x)
    (isPolyTimeFun_placeOf.comp ((isPolyTimeFun_slotTable.comp
      (isPolyTimeFun_crossingsOf.comp IsPolyTimeFun.id.fst.listLength)).pair
        IsPolyTimeFun.id.snd))).comp isPolyTimeFun_items

theorem isPolyTimeFun_layoutTets : IsPolyTimeFun layoutTets :=
  exteriorTets (layoutPolygon IsPolyTimeFun.id) ((const 2).mul (layoutSpan IsPolyTimeFun.id))

theorem isPolyTimeFun_acceptsLayoutDisc :
    IsPolyTimeFun fun p : Word × LayoutDiscCertificate => acceptsLayoutDisc p.1 p.2 := by
  have hx : IsPolyTimeFun fun p : Word × LayoutDiscCertificate => p.1 := IsPolyTimeFun.id.fst
  have hd : IsPolyTimeFun fun p : Word × LayoutDiscCertificate => layoutInput p.1 p.2.1 :=
    (isPolyTimeFun_crossingsIn.comp hx).pair
      ((isPolyTimeFun_partnersIn.comp hx).pair IsPolyTimeFun.id.snd.fst)
  exact (isPolyTimeFun_isPlanarKnotCode.comp hx).and
    (((isPolyTimeFun_crossingsIn.comp hx).beq (const 0)).or ((layoutIsValid hd).and
      (normalDiscCheck (isPolyTimeFun_layoutTets.comp hd) (exteriorMeridians (layoutPolygon hd))
        IsPolyTimeFun.id.snd.snd)))

/-- A code shows its crossings and its partners. -/
theorem layoutInput_code (D : UnorientedDiagram) (t : LayoutTable) :
    layoutInput ⟨D.code⟩ t = (D.numCrossings, edgeTable D, t) := by
  have hitems : splitWords ⟨pairSnd D.code⟩ =
      D.partnerList.map fun x => (⟨slotCode x⟩ : Word) := by
    rw [UnorientedDiagram.code, pairSnd_pairCode, ← listCode_map_slotCode, splitWords_listCode]
  have hn : crossingsOf (D.partnerList.map fun x => (⟨slotCode x⟩ : Word)).length =
      D.numCrossings := by
    rw [List.length_map, length_partnerList, Nat.mul_comm, crossingsOf_mul_four]
  simp only [layoutInput, crossingsIn, partnersIn, hitems, hn, partnerPlaces_partnerList]

/-- The bound that the tables give is one for the polygon. -/
theorem radius_polygon_le (d : LayoutTable.Input) :
    LatticePolygon.radius (LayoutTable.polygon d) ≤ 2 * LayoutTable.span d := by
  have key : ∀ (l : List (ℤ × ℤ × ℤ)) (M : ℕ), (∀ v ∈ l, v.1.natAbs ≤ M ∧ v.2.1.natAbs ≤ M ∧
      v.2.2.natAbs ≤ M) → LatticePolygon.radius l ≤ M := fun l M => by
    induction l with
    | nil => exact fun _ => Nat.zero_le _
    | cons v l ih =>
      intro h
      have h₁ := h v List.mem_cons_self
      have h₂ := ih fun w hw => h w (List.mem_cons_of_mem _ hw)
      simp only [LatticePolygon.radius, List.foldr_cons] at h₂ ⊢
      omega
  exact key _ _ fun v hv => LayoutTable.natAbs_polygon_le d hv

/-- A problem on knot codes whose positive instances with crossings are, for every valid layout,
the codes whose grid exterior has a vertex disc, is in NP. -/
theorem mem_NP_of_layoutDiscs {P' : UnorientedDiagram → Prop}
    (hplanar : ∀ D, P' D → D.IsPlanar ∧ D.IsKnotDiagram)
    (h0 : ∀ D : UnorientedDiagram, D.IsPlanar → D.IsKnotDiagram → D.numCrossings = 0 → P' D)
    (hlayout : ∀ D : UnorientedDiagram, D.IsPlanar → ∃ P : D.Layout, P.IsValid)
    (hpoly : ∀ (D : UnorientedDiagram) (P : D.Layout), D.IsKnotDiagram → 0 < D.numCrossings →
      P.IsValid → IsLatticePolygon P.latticePolygon)
    (hdisc : ∀ (D : UnorientedDiagram) (P : D.Layout), D.IsPlanar → D.IsKnotDiagram →
      0 < D.numCrossings → P.IsValid →
      (P' D ↔ ∃ v, NormalDisc.IsVertexDisc (LatticePolygon.exterior P.latticePolygon)
        (LatticePolygon.meridians P.latticePolygon) v)) :
    problemLanguage UnorientedDiagram.code P' ∈ NP := by
  obtain ⟨dec, hdec, hdec'⟩ : IsReadable LayoutDiscCertificate := by
    have hV : IsReadable GridPoint :=
      (isReadable_int.prod (isReadable_int.prod isReadable_int).lex).lex
    have hT : IsReadable (NormalDisc.Tet GridPoint) := hV.prod (hV.prod (hV.prod hV))
    have hD : IsReadable (NormalDisc.DiscType GridPoint) := hT.prod hV.list
    exact ((isReadable_nat.list.prod (isReadable_nat.list.prod
      (isReadable_nat.list.prod isReadable_nat.list)))).prod
      (((hD.prod isReadable_int).list).prod
        (hD.prod ((((hT.prod hT).prod (hV.list.prod hV)).prod isReadable_int).list.list)))
  obtain ⟨Bc, hBc⟩ := NormalDisc.exists_certificate (V := GridPoint)
  obtain ⟨qt, hqt⟩ := LayoutTable.exists_length_code_ofLayout_le
  obtain ⟨cn, hcn⟩ := isPolyTimeFun_crossingsIn.exists_length_le
  obtain ⟨cL, hcL⟩ := isPolyTimeFun_partnersIn.exists_length_le
  obtain ⟨cT, hcT⟩ := isPolyTimeFun_layoutTets.exists_length_le
  let V : Language Bool := {z | acceptsLayoutDisc ⟨pairFst z⟩ (dec ⟨pairSnd z⟩) = true}
  refine ⟨2 * qt.comp cn + 1 + Bc.comp (cT.comp (2 * cn + 1 + (2 * cL + 1 + qt.comp cn))),
    V, ?_, fun x => ?_⟩
  · exact (isPolyTimeFun_acceptsLayoutDisc.comp
      ((of_code (f := fun w : Word => (⟨pairFst w.bits⟩ : Word)) programComputable_pairFst
        fun _ => rfl).pair (hdec.comp (of_code (f := fun w : Word => (⟨pairSnd w.bits⟩ : Word))
          programComputable_pairSnd fun _ => rfl)))).mem_P fun z => Iff.rfl
  have haccept : ∀ y, pairCode x y ∈ V ↔ acceptsLayoutDisc ⟨x⟩ (dec ⟨y⟩) = true := fun y => by
    show acceptsLayoutDisc ⟨pairFst _⟩ (dec ⟨pairSnd _⟩) = true ↔ _
    rw [pairFst_pairCode, pairSnd_pairCode]
  have hn : ∀ D : UnorientedDiagram, D.code = x → crossingsIn ⟨x⟩ = D.numCrossings := fun D hD => by
    have := congrArg Prod.fst (layoutInput_code D default)
    rwa [hD] at this
  have hlists : ∀ (D : UnorientedDiagram) (t : LayoutTable), D.code = x → D.IsKnotDiagram →
      0 < D.numCrossings → (LayoutTable.toLayout D t).IsValid →
      IsLatticePolygon (LayoutTable.polygon (layoutInput ⟨x⟩ t)) ∧
        LayoutTable.polygon (layoutInput ⟨x⟩ t) = (LayoutTable.toLayout D t).latticePolygon := by
    intro D t hD hk hpos hval
    rw [← hD, layoutInput_code, LayoutTable.polygon_eq]
    exact ⟨hpoly D _ hk hpos hval, rfl⟩
  constructor
  · rintro ⟨D, hP, rfl⟩
    obtain ⟨hpl, hk⟩ := hplanar D hP
    have hcode : isPlanarKnotCode ⟨D.code⟩ = true :=
      (isPlanarKnotCode_iff _).2 ⟨D, hpl, hk, rfl⟩
    rcases Nat.eq_zero_or_pos D.numCrossings with hz | hpos
    · refine ⟨[], Nat.zero_le _, (haccept []).2 ?_⟩
      simp [acceptsLayoutDisc, hcode, hn D rfl, hz]
    obtain ⟨P, hval⟩ := hlayout D hpl
    have hP' : LayoutTable.toLayout D (LayoutTable.ofLayout P) = P :=
      LayoutTable.toLayout_ofLayout P
    obtain ⟨hpol, hpeq⟩ := hlists D (LayoutTable.ofLayout P) rfl hk hpos (hP'.symm ▸ hval)
    rw [hP'] at hpeq
    obtain ⟨v, hv⟩ := (hdisc D P hpl hk hpos hval).1 hP
    set d := layoutInput ⟨D.code⟩ (LayoutTable.ofLayout P) with hd
    have hne : (LatticePolygon.meridians (LayoutTable.polygon d)).Nonempty :=
      Finset.image_nonempty.2 (Finset.nonempty_range_iff.2 hpol.length_pos.ne')
    rw [← hpeq] at hv
    obtain ⟨c, hc, hclen⟩ := hBc _ (layoutTets d) _ _
      (ExteriorList.lists_tets _ _ (radius_polygon_le d)) hpol.isPseudoManifold_exterior
      (ExteriorList.listsLoops_meridians hpol) hne v hv
    refine ⟨code (LayoutTable.ofLayout P, c), ?_, (haccept _).2 ?_⟩
    · have h₁ : (code (LayoutTable.ofLayout P)).length ≤ qt.eval (cn.eval D.code.length) := by
        refine (hqt D P hval).trans (monotone_eval_nat qt ?_)
        have := hcn ⟨D.code⟩
        rwa [length_code_nat, hn D rfl] at this
      have h₂ : (code d).length ≤
          (2 * cn + 1 + (2 * cL + 1 + qt.comp cn)).eval D.code.length := by
        have a₁ : (code (crossingsIn ⟨D.code⟩)).length ≤ cn.eval D.code.length := hcn _
        have a₂ : (code (partnersIn ⟨D.code⟩)).length ≤ cL.eval D.code.length := hcL _
        simp only [hd, layoutInput, length_code_prod, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_ofNat, Polynomial.eval_one, Polynomial.eval_comp] at h₁ ⊢
        omega
      have h₃ := monotone_eval_nat Bc ((hcT d).trans (monotone_eval_nat cT h₂))
      simp only [length_code_prod, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_ofNat, Polynomial.eval_one, Polynomial.eval_comp] at h₁ h₃ hclen ⊢
      omega
    · rw [hdec']
      simp only [acceptsLayoutDisc, hcode, Bool.true_and, Bool.or_eq_true, Bool.and_eq_true]
      refine .inr ⟨?_, hc⟩
      rw [layoutInput_code]
      exact (LayoutTable.isValid_iff _).2 (hP'.symm ▸ hval)
  · rintro ⟨y, -, hy⟩
    rw [haccept] at hy
    simp only [acceptsLayoutDisc, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hy
    obtain ⟨hcode, hy⟩ := hy
    obtain ⟨D, hpl, hk, hD⟩ := (isPlanarKnotCode_iff _).1 hcode
    refine ⟨D, ?_, hD⟩
    rcases hy with hz | ⟨hval, hc⟩
    · exact h0 D hpl hk (hn D hD ▸ hz)
    rcases Nat.eq_zero_or_pos D.numCrossings with hz | hpos
    · exact h0 D hpl hk hz
    set t := (dec ⟨y⟩).1
    have hd : layoutInput ⟨x⟩ t = (D.numCrossings, edgeTable D, t) := by
      rw [← layoutInput_code, hD]
    rw [hd, LayoutTable.isValid_iff] at hval
    obtain ⟨hpol, hpeq⟩ := hlists D t hD hk hpos hval
    refine (hdisc D _ hpl hk hpos hval).2 ?_
    rw [← hpeq]
    exact (ExteriorList.lists_tets _ _ (radius_polygon_le _)).exists_isVertexDisc_of_check
      hpol.isPseudoManifold_exterior (ExteriorList.listsLoops_meridians hpol) hc

end Canon.Complexity
