/-
Codes of pieces exist for actions on trees with standard models at the vertices.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.ModelGraph

/-!
# Codes of pieces from models at the vertices

A group that acts on a tree, with standard models at the vertices, is the group of a code of a
piece that passes its test, and each vertex of the code is a renumbered model.

## Main results

* `LowDimensionalTopology.Refuter.IsStandardVertex.of_renumbering`.
* `LowDimensionalTopology.Refuter.exists_modelledCode`.
-/

open LowDimensionalTopology.GraphSystems LowDimensionalTopology.AffineGluing LowDimensionalTopology.Splitting MulAction
open NormalSurfaces.Conjugacy (GenWord)
open Canon.TreeSplitting (PreservesAdj NoInversion)

noncomputable section

namespace LowDimensionalTopology.Refuter

/-- **A renumbered standard vertex is standard**, with the selected ends. -/
theorem IsStandardVertex.of_renumbering {G G' : Type} [Group G] [Group G'] {Y : MarkedVertex G}
    {Z : MarkedVertex G'} {ψ : G ≃* G'} {σ τ : ℕ → ℕ} (h : Y.IsRenumbering Z ψ σ τ)
    (hnd : Z.ends.Nodup) {sel : List ℕ} (hsel : ∀ e ∈ sel, e ∈ Z.ends) {q : ℕ → Bool}
    (hq : ∀ e ∈ Y.ends, q e = true ↔ σ e ∈ sel) {s s' : Prop} (hs : s' ↔ s)
    (hZ : IsStandardVertex { Z with ends := sel } s) :
    IsStandardVertex { Y with ends := Y.ends.filter q } s' := by
  have hmem : ∀ e ∈ Y.ends.filter q, e ∈ Y.ends ∧ σ e ∈ sel := fun e he => by
    obtain ⟨he, heq⟩ := List.mem_filter.1 he
    exact ⟨he, (hq e he).1 heq⟩
  have hσ : ∀ e ∈ Y.ends, ∀ e' ∈ Y.ends, σ e = σ e' → e = e' := fun e he e' he' =>
    List.inj_on_of_nodup_map (h.ends_eq ▸ hnd) he he'
  have hr : ∀ e ∈ Y.ends, ∀ g, g ∈ (Y.mark e).range ↔ ψ g ∈ (Z.mark (σ e)).range := fun e he g => by
    rw [h.mark_eq e he, MarkedEnd.range_map]
    exact (Subgroup.mem_map_iff_mem ψ.injective).symm
  refine ⟨fun g => ?_, fun a ha hfin => ?_, fun e he => ?_, fun e he => ?_,
    fun hns e he e' he' g hg a ha hga hpar => ?_, fun hns => ?_, fun hsm => ?_,
    fun hsm a b ha hb => ?_⟩
  · have hZg := hZ.fibre_conj (ψ g)
    simp only [h.fibre_eq, ← map_inv, ← map_mul, ψ.injective.eq_iff] at hZg
    exact hZg
  · refine ψ.injective ?_
    rw [map_one]
    exact hZ.torsionFree (ψ a) ((h.parity_eq a).trans ha) (ψ.toMonoidHom.isOfFinOrder hfin)
  · obtain ⟨he, hes⟩ := hmem e he
    have hinj := hZ.injective _ hes
    simp only [h.mark_eq e he] at hinj ⊢
    rcases hm : Y.mark e with m | m <;> rw [hm] at hinj <;>
      exact Function.Injective.of_comp hinj
  · obtain ⟨he, hes⟩ := hmem e he
    have hev := hZ.evenEnd _ hes
    simp only [h.mark_eq e he] at hev ⊢
    rcases hm : Y.mark e with m | m <;>
      simp only [hm, MarkedEnd.map, IsEvenEnd, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        h.parity_eq] at hev ⊢ <;>
      exact hev
  · obtain ⟨he, hes⟩ := hmem e he
    obtain ⟨he', hes'⟩ := hmem e' he'
    obtain ⟨n, hn, j, hj⟩ := hZ.star (hs.not.1 hns) _ hes _ hes' (ψ g)
      (fun heq => (hr e he g).not.1 (hg (hσ e he e' he' heq))) (ψ a) ((hr e he a).1 ha)
      (by simpa only [map_mul, map_inv] using (hr e' he' (g⁻¹ * a * g)).1 hga)
      ((h.parity_eq a).trans hpar)
    refine ⟨n, hn, j, ψ.injective ?_⟩
    rw [map_pow, map_zpow, ← h.fibre_eq]
    exact hj
  · exact (hZ.rigid (hs.not.1 hns)).congr (((ψ.subgroupMap Y.parity.ker).trans
      (MulEquiv.subgroupCongr (by
        ext a
        obtain ⟨a, rfl⟩ := ψ.surjective a
        simp [h.parity_eq]))).symm)
  · obtain ⟨e₀, he₀, g, hg, hcov⟩ := hZ.small_end (hs.1 hsm)
    replace he₀ : sel = [e₀] := he₀
    obtain ⟨e, he, hee⟩ : ∃ e ∈ Y.ends, σ e = e₀ := by
      have : e₀ ∈ Z.ends := hsel _ (he₀.symm ▸ List.mem_singleton_self e₀)
      rwa [← h.ends_eq, List.mem_map] at this
    subst hee
    have hfil : Y.ends.filter q = [e] := by
      refine List.perm_singleton.1 ((List.perm_ext_iff_of_nodup ?_ (List.nodup_singleton e)).2
        fun d => ⟨fun hd => ?_, fun hd => ?_⟩)
      · exact ((List.Nodup.of_map σ (h.ends_eq ▸ hnd))).filter q
      · obtain ⟨hd, hds⟩ := hmem d hd
        have hsing : σ d ∈ [σ e] := by rw [← he₀]; exact hds
        exact List.mem_singleton.2 (hσ d hd e he (List.mem_singleton.1 hsing))
      · rw [List.mem_singleton.1 hd]
        exact List.mem_filter.2 ⟨he, (hq e he).2
          (by rw [he₀]; exact List.mem_singleton_self _)⟩
    obtain ⟨g, rfl⟩ := ψ.surjective g
    refine ⟨e, hfil, g, (hr e he g).not.2 hg, fun k => ?_⟩
    have hk := hcov (ψ k)
    rwa [← map_inv, ← map_mul, ← hr e he, ← hr e he] at hk
  · have hZab := hZ.small_squares (hs.1 hsm) (ψ a) (ψ b) ((h.parity_eq a).trans ha)
      ((h.parity_eq b).trans hb)
    rw [← map_mul, ← map_mul] at hZab
    exact hZab.of_map ψ.injective

variable {O : Type} [Group O] {X : Type} [MulAction O X] {T : SimpleGraph X}
  {χ : O →* Multiplicative (ZMod 2)} {M : ∀ x, VertexModel T χ x} {small klein : Set X}

/-- The value of the bit of an element of the parities. -/
theorem parityVal_decide : ∀ z : Multiplicative (ZMod 2), parityVal (decide (z ≠ 1)) = z := by
  decide

/-- **An action on a tree with standard models has a code of a piece modelled on them.** -/
theorem exists_modelledCode (hT : T.IsTree) (hadj : PreservesAdj O T) (hinv : NoInversion O T)
    (hfin : ∃ s : Finset (X × X), ∀ x y, T.Adj x y → ∃ g : O, (g • x, g • y) ∈ s)
    (h : HasStandardModels M small klein) :
    ∃ (c : PieceCode) (χc : listedGroup c.1.toGraphCode.presentation →* Multiplicative (ZMod 2))
      (m : ∀ e : ℕ × ℕ, MarkedEnd (listedGroup (c.1.toGraphCode.vertex e.1)))
      (Ψ : listedGroup c.1.toGraphCode.presentation ≃* O)
      (pos : Fin c.1.toGraphCode.numVertices → X),
      IsModelledCode M small klein c χc m Ψ pos := by
  classical
  have hadj' : ∀ (g : O) {x y : X}, T.Adj x y → T.Adj (g • x) (g • y) :=
    fun g _ _ he => hadj g he
  obtain ⟨n, pos, root, rank, hpos, hcov, hpar⟩ := GraphGroup.exists_positions hT hadj' hfin
  obtain ⟨nd, src, rev, elem, hrev, hne, helem, hdadj, hcover, hinj, hone⟩ :=
    GraphGroup.exists_darts hadj' hinv hfin pos hpos hcov
  choose par hrank hparadj using hpar
  choose parent hp₁ hp₂ _ using fun v hv => hone _ _ (hparadj v hv)
  obtain ⟨endAt, g, hchoice⟩ :=
    exists_edgeChoice M pos src rev elem hrev hne helem hdadj hcover hinj
  obtain ⟨c₁, eV, m, ψ, k, Ψ, hwf, hmarks, hvertex, hψ, hincl, hnum, hmark, hkind, hglued,
      hdarts, hdarts'⟩ :=
    exists_markedCode hchoice parent hp₂ (fun v hv => by rw [hp₁]; exact hrank v hv) hrev hne hT
      hadj' hpos hcov
  -- the data of the kinds
  choose mirrorWord hmirror using fun x j => exists_listedVal_eq ((M x).vertex.mirror j)
  choose fibreWord hfibre using fun x => exists_listedVal_eq (M x).vertex.fibre
  let coords : X → ℕ → ℤ × ℤ := fun x e =>
    if hp : ∃ p, coordVal ((M x).vertex.mark e) p = (M x).vertex.fibre then hp.choose else (0, 0)
  let K : X → KindData := fun x => ((M x).vertex.mirrors.map (mirrorWord x),
    if (M x).vertex.fibre = 1 then none
      else some (fibreWord x, (M x).vertex.ends.map (coords x)),
    if x ∈ small then some (decide (x ∈ klein)) else none)
  let χc := χ.comp Ψ.toMonoidHom
  let bits := (List.range c₁.toGraphCode.presentation.1).map fun j =>
    decide (χc (listedVal _ [(j, true)]) ≠ 1)
  let c : PieceCode := (c₁, bits, List.ofFn fun v => K (pos (eV v)))
  have hK : ∀ v : Fin c₁.toGraphCode.numVertices, c.kind v = K (pos (eV v)) := fun v => by
    simp [c, PieceCode.kind]
  have hK' : ∀ w, c.kind (eV.symm w : ℕ) = K (pos w) := fun w => by
    rw [hK, eV.apply_symm_apply]
  have hsmall : ∀ w, c.isSmall (eV.symm w : ℕ) = true ↔ pos w ∈ small := fun w => by
    by_cases hw : pos w ∈ small <;> simp [PieceCode.isSmall, hK', K, hw]
  have hsmall' : ∀ v : Fin c₁.toGraphCode.numVertices,
      c.isSmall v = true ↔ pos (eV v) ∈ small := fun v => by
    rw [← hsmall (eV v), eV.symm_apply_apply]
  have hbits : ∀ w, χc (listedVal _ w) =
      parityVal (wordParity c₁.toGraphCode.presentation.1 bits w) := fun w => by
    rw [← PieceCode.lift_parityVal]
    refine DFunLike.congr_fun (show χc.comp (PresentedGroup.mk _) = _ from
      FreeGroup.ext_hom _ _ fun j => ?_) (FreeGroup.mk w)
    rw [MonoidHom.comp_apply, FreeGroup.lift_apply_of]
    rcases lt_or_ge j c₁.toGraphCode.presentation.1 with hj | hj
    · simp only [bits, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj,
        Option.map_some, Option.getD_some, decide_eq_true hj, Bool.true_and]
      exact (parityVal_decide _).symm
    · simp only [decide_eq_false (not_lt.2 hj), Bool.false_and]
      exact (congrArg χc (listedVal_of_le hj)).trans (map_one _)
  have hparity : c.parityTest = true := by
    simp only [PieceCode.parityTest, List.all_eq_true, List.mem_range, Bool.not_eq_true']
    intro j hj
    change wordParity c₁.toGraphCode.presentation.1 bits
      (c₁.toGraphCode.presentation.2.getD j []) = false
    change j < c₁.toGraphCode.presentation.2.length at hj
    rw [List.getD_eq_getElem _ _ hj]
    have h1 := hbits (c₁.toGraphCode.presentation.2[j])
    rw [listedVal_relator (List.getElem_mem hj), map_one] at h1
    revert h1
    generalize wordParity _ _ _ = b
    cases b
    · exact fun _ => rfl
    · exact fun h1 => absurd h1 (by decide)
  have hplace : ∀ d, endPlace M pos src endAt d < (M (pos (src d))).vertex.ends.length ∧
      (M (pos (src d))).vertex.ends.getD (endPlace M pos src endAt d) 0 = endAt d := fun d => by
    have hlt := List.idxOf_lt_length_iff.2 ((M _).glued_subset _ (hchoice.mem d))
    exact ⟨hlt, by rw [endPlace, List.getD_eq_getElem _ _ hlt, List.getElem_idxOf]⟩
  have hcoord : ∀ d, (M (pos (src d))).vertex.fibre ≠ 1 →
      coordVal ((M (pos (src d))).vertex.mark (endAt d))
        (c.fibreCoord ((eV.symm (src d) : ℕ), endPlace M pos src endAt d)) =
      (M (pos (src d))).vertex.fibre := fun d hf => by
    have hex := (M (pos (src d))).fibre_coord hf _ ((M _).glued_subset _ (hchoice.mem d))
    obtain ⟨hlt, hget⟩ := hplace d
    have hlt' : (M (pos (src d))).vertex.ends[endPlace M pos src endAt d] = endAt d := by
      rwa [List.getD_eq_getElem _ _ hlt] at hget
    simp only [PieceCode.fibreCoord, hK', K, if_neg hf, Option.getD_some]
    rw [List.getD_eq_getElem _ _ (by rwa [List.length_map]), List.getElem_map, hlt']
    simp only [coords, dif_pos hex]
    exact hex.choose_spec
  have hdartTest : ∀ δ ∈ c.darts, c.dartTest δ = true := by
    intro δ hδ
    obtain ⟨d, a, hends, hglue⟩ := hdarts δ hδ
    obtain ⟨ab, C⟩ := δ
    simp only at hends hglue
    subst hends
    simp only [PieceCode.dartTest]
    by_cases hfa : (M (pos (src d))).vertex.fibre = 1
    · simp [hK', K, hfa]
    by_cases hsa : pos (src d) ∈ small
    · simp [(hsmall _).2 hsa, hK', K, hfa]
    have hFa : (M (pos (src d))).fibreVal ≠ 1 := fun hF =>
      hfa ((M _).equiv.injective (Subtype.ext (by simpa [VertexModel.fibreVal] using hF)))
    have hadjd : T.Adj (pos (src d)) (a • pos (src (rev d))) := by
      rw [hglue.smul_eq]
      exact (M _).adj _ (hchoice.mem d)
    by_cases hsb : pos (src (rev d)) ∈ small
    · obtain ⟨hkl, hleft, hN⟩ := h.fibre_ne_small _ _ a hsa hsb hadjd hFa
      obtain ⟨e, hees, z, hz, -⟩ := (h.standard (pos (src (rev d)))).small_end hsb
      obtain rfl : endAt (rev d) = e := by
        have hm : endAt (rev d) ∈ [e] := by
          rw [← hees]
          exact hchoice.mem (rev d)
        exact List.mem_singleton.1 hm
      have hco := hglue.fibre_coord_ne (hchoice.mem _) hN hz
        (h.klein_conj _ hsb hkl _ ((M _).glued_subset _ (hchoice.mem _)) z hz) hfa (hcoord d hfa)
      have hnot : (c.1.endWords ((eV.symm (src (rev d)) : ℕ),
          endPlace M pos src endAt (rev d))).1 = false := by
        show (c₁.endWords _).1 = false
        rw [hkind _ _ (hplace _).1, (hplace _).2]
        have hl := hleft _ (hchoice.mem (rev d))
        revert hl
        cases (M (pos (src (rev d)))).vertex.mark (endAt (rev d)) <;> simp
      simp [(hsmall _).2 hsb, Bool.eq_false_iff.2 ((hsmall _).not.2 hsa), hK', K, hfa, hsb, hkl,
        hco.1, hco.2, hnot]
    · by_cases hfb : (M (pos (src (rev d)))).vertex.fibre = 1
      · simp [Bool.eq_false_iff.2 ((hsmall _).not.2 hsa),
          Bool.eq_false_iff.2 ((hsmall _).not.2 hsb), hK', K, hfa, hfb]
      have hdet := hglue.fibre_det_ne (hchoice.mem _) (h.fibre_ne _ _ a hsa hsb hadjd) hfa hfb
        (hcoord d hfa) (hcoord (rev d) hfb)
      simp [Bool.eq_false_iff.2 ((hsmall _).not.2 hsa),
        Bool.eq_false_iff.2 ((hsmall _).not.2 hsb), hK', K, hfa, hfb, hdet]
  have hsmallTest : ∀ v < c.1.1.length, c.smallTest v = true := by
    intro v hv
    have hv' : v < c₁.toGraphCode.numVertices := by
      simpa [c, GraphCode.numVertices, MarkedCode.toGraphCode] using hv
    obtain ⟨w, hw⟩ : ∃ w, (eV.symm w : ℕ) = v := ⟨eV ⟨v, hv'⟩, by simp⟩
    subst hw
    by_cases hs : pos w ∈ small
    · obtain ⟨e, hends, he, hrigid⟩ := h.small_end _ hs
      obtain ⟨d, rfl, rfl⟩ := hchoice.surj w e he
      obtain ⟨δ, hδ, hδ1⟩ := hdarts' d
      obtain ⟨k, hk, hkδ⟩ := List.getElem_of_mem (show δ ∈ c.darts from hδ)
      have htgt : pos (src (rev d)) ∉ small := fun hmem => hrigid <| by
        obtain ⟨C, hC⟩ := hchoice.gluing d
        rw [← hC.smul_eq]
        exact h.smul_mem _ _ hmem
      simp only [PieceCode.smallTest, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
        List.any_eq_true, List.mem_range, Bool.not_eq_true']
      refine Or.inr ⟨?_, k, hk, ?_, ?_⟩
      · show c₁.numEnds _ = 1
        rw [hnum, hends, List.length_singleton]
      · rw [List.getD_eq_getElem _ _ hk, hkδ, hδ1]
      · rw [List.getD_eq_getElem _ _ hk, hkδ, hδ1]
        exact Bool.eq_false_iff.2 ((hsmall _).not.2 htgt)
    · simp [PieceCode.smallTest, Bool.eq_false_iff.2 ((hsmall _).not.2 hs)]
  -- the renumberings
  let σ : Fin c₁.toGraphCode.numVertices → ℕ → ℕ := fun v e =>
    (M (pos (eV v))).vertex.ends.getD (e - c₁.endNumber (v, 0)) 0
  let τ : Fin c₁.toGraphCode.numVertices → ℕ → ℕ := fun v j =>
    (M (pos (eV v))).vertex.mirrors.getD (j - c.mirrorOffset v) 0
  have hnumv : ∀ v : Fin c₁.toGraphCode.numVertices,
      c₁.numEnds v = (M (pos (eV v))).vertex.ends.length := fun v => by
    rw [← hnum (eV v), eV.symm_apply_apply]
  have hsub : ∀ (v : Fin c₁.toGraphCode.numVertices) i,
      c₁.endNumber (v, i) - c₁.endNumber (v, 0) = i := fun v i => by
    simp [MarkedCode.endNumber]
  have hinclχ : ∀ v a, χc (c₁.toGraphCode.incl v a) = (M (pos (eV v))).vertex.parity (ψ v a) :=
    fun v a => by
    show χ (Ψ _) = _
    rw [hincl, map_mul, map_mul, map_inv, mul_right_comm, mul_inv_cancel, one_mul,
      (M _).parity_eq]
  have hren : ∀ v : Fin c₁.toGraphCode.numVertices,
      (c.markedVertex χc m v).IsRenumbering (M (pos (eV v))).vertex (ψ v) (σ v) (τ v) ∧
      ∀ e ∈ (c.markedVertex χc m v).ends,
        e ∈ c₁.gluedEnds ↔ σ v e ∈ (M (pos (eV v))).glued := by
    intro v
    have hends : ∀ e ∈ (c.markedVertex χc m v).ends,
        ∃ i < c₁.numEnds v, e = c₁.endNumber (v, i) := fun e he => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 he
      exact ⟨i, List.mem_range.1 hi, rfl⟩
    refine ⟨⟨fun a => (hinclχ v a).symm, ?_, fun e he => ?_, ?_, fun j hj => ?_, ?_⟩,
      fun e he => ?_⟩
    · refine List.ext_getElem ?_ fun i h1 h2 => ?_
      · simp [PieceCode.markedVertex, c, hnumv v]
      · simp only [PieceCode.markedVertex, List.getElem_map, List.getElem_range]
        show σ v (c₁.endNumber ((v : ℕ), i)) = _
        simp only [σ, hsub, List.getD_eq_getElem _ _ h2]
    · obtain ⟨i, hi, rfl⟩ := hends e he
      rw [show (c.markedVertex χc m v).mark (c₁.endNumber ((v : ℕ), i)) = m (v, i) from
        PieceCode.mark_endNumber (c := c) v i]
      simp only [σ, hsub]
      exact hmark v i hi
    · refine List.ext_getElem ?_ fun i h1 h2 => ?_
      · simp [PieceCode.markedVertex, hK, K]
      · simp only [PieceCode.markedVertex, List.getElem_map, List.getElem_range]
        simp only [τ, Nat.add_sub_cancel_left, List.getD_eq_getElem _ _ h2]
    · simp only [PieceCode.markedVertex, List.mem_map, List.mem_range, hK, K,
        List.length_map] at hj ⊢
      obtain ⟨i, hi, rfl⟩ := hj
      simp only [τ, Nat.add_sub_cancel_left]
      rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (by rwa [List.length_map]),
        List.getElem_map]
      exact ((hψ v _).trans (hmirror _ _)).symm
    · show _ = ψ v (listedVal _ ((c.kind v).2.1.getD ([], [])).1)
      rw [hψ, hK]
      by_cases hf : (M (pos (eV v))).vertex.fibre = 1
      · simp [K, hf]
      · simp [K, hf, hfibre]
    · obtain ⟨i, hi, rfl⟩ := hends e he
      rw [hnumv] at hi
      have hg := hglued (eV v) i hi
      rw [eV.symm_apply_apply] at hg
      simp only [σ, hsub]
      exact hg
  refine ⟨c, χc, m, Ψ, fun v => pos (eV v),
    ⟨PieceCode.isStandard_iff.2 ⟨hwf, hparity, hsmallTest, hdartTest⟩, hbits, hmarks,
      fun v => ?_, fun v => ?_, fun _ => rfl,
      fun v w a ha => eV.injective (hpos _ _ a ha), fun x => ?_, hsmall', fun v => ?_,
      fun v hf => by simp [hK, K, hf], hvertex,
      fun v => ⟨ψ v, σ v, τ v, k (eV v), hψ v, (hren v).1, (hren v).2, hincl v⟩⟩⟩
  · refine ⟨fun f hf i hi => ?_, fun hkl z hz a b => ?_⟩
    · change f ∈ (c.kind v).2.1 at hf
      rw [hK] at hf
      change i < c₁.numEnds v at hi
      have hi' : i < (M (pos (eV v))).vertex.ends.length := hnumv v ▸ hi
      by_cases hfib : (M (pos (eV v))).vertex.fibre = 1
      · simp [K, hfib] at hf
      simp only [K, if_neg hfib, Option.mem_def, Option.some.injEq] at hf
      subst hf
      refine (ψ v).injective ?_
      rw [hψ, hfibre, show ψ v (coordVal (m ((v : ℕ), i)) _) = _ from
        (coordVal_map (ψ v).toMonoidHom _ _).symm, ← hmark v i hi]
      simp only [PieceCode.fibreCoord, hK, K, if_neg hfib, Option.getD_some]
      rw [List.getD_eq_getElem _ _ hi', List.getD_eq_getElem _ _ (by rwa [List.length_map]),
        List.getElem_map]
      have hex := (M (pos (eV v))).fibre_coord hfib _ (List.getElem_mem hi')
      simp only [coords, dif_pos hex]
      exact hex.choose_spec
    · rw [hK] at hkl
      obtain ⟨hs, hk'⟩ : pos (eV v) ∈ small ∧ pos (eV v) ∈ klein := by
        by_cases hs : pos (eV v) ∈ small <;> simp [K, hs] at hkl ⊢
        exact hkl
      obtain ⟨e, he, -, -⟩ := h.small_end _ hs
      have hmk := hmark v 0 (by rw [hnumv, he]; exact Nat.zero_lt_one)
      rw [he, List.getD_cons_zero] at hmk
      have hc := h.klein_conj _ hs hk' e (he ▸ List.mem_singleton_self e) (ψ v z) (by
        rw [hmk, MarkedEnd.range_map]
        exact fun hin => hz ((Subgroup.mem_map_iff_mem (ψ v).injective).1 hin)) a b
      rw [hmk, coordVal_map, coordVal_map] at hc
      simp only [MulEquiv.coe_toMonoidHom, ← map_inv, ← map_mul] at hc
      exact (ψ v).injective hc
  · exact IsStandardVertex.of_renumbering (hren v).1 (M _).nodup (M _).glued_subset
      (fun e he => by simpa using (hren v).2 e he) (hsmall' v) (h.standard _)
  · obtain ⟨w, a, ha⟩ := hcov x
    exact ⟨eV.symm w, a, by rw [eV.apply_symm_apply]; exact ha⟩
  · rw [hK]
    by_cases hs : pos (eV v) ∈ small <;> simp [K, hs]

end LowDimensionalTopology.Refuter
