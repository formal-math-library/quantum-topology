import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.CompositeCollapse
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.CompositeInjective
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Tensor.LineBar
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.ColimitInvariance
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.ConstantCylinder
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.EquivalentMapsInvertible

/-!
# Bar constructions of composite algebras are tensor stable

By induction on the lengths of the intervals between the end points: an interval of length at
least two splits at its last but one vertex, and the bar construction becomes one along a line of
tensor products of shorter ones.
-/

open CategoryTheory Limits MonoidalCategory Opposite Simplicial
open CartesianMonoidalCategory (fst lift)

universe u

namespace Canon

namespace MultiSimplex

variable {n : ℕ} {k : MultiSimplex n}

/-- The sum of the lengths of the intervals between the end points of `φ`. -/
def totalLength (φ : one n ⟶ k) : ℕ :=
  ∑ i, (((φ i).toOrderHom 1 : ℕ) - ((φ i).toOrderHom 0 : ℕ))

/-- An interval of length at least two in the direction `j` splits at its last but one vertex:
`φ` is the long edge of `[2]` in that direction, collapsed and then put in injectively. -/
theorem exists_split (φ : one n ⟶ k) (j : Fin n)
    (hj : ((φ j).toOrderHom 0 : ℕ) + 2 ≤ (φ j).toOrderHom 1) :
    ∃ (k₀ : MultiSimplex n) (c : (lineThrough j).obj two ⟶ k₀) (g : k₀ ⟶ k),
      IsCellular c ∧ IsElementaryCollapse c ∧ (∀ i, Function.Injective (g i).toOrderHom) ∧
      (endsMap ((lineThrough j).obj two) ≫ c) ≫ g = φ ∧
      (∀ ψ : one n ⟶ k₀, IsCellular ψ → totalLength (ψ ≫ g) < totalLength φ) ∧
      ∀ ξ : ActiveOver k, noSkipOver g ξ.obj →
        endsMap ξ.obj.left ≫ ξ.obj.hom = φ → ∀ d : Cell ξ.obj.left,
          totalLength (cellMap d ≫ ξ.obj.hom) < totalLength φ := by
  let s : Fin n → ℕ := fun i ↦ (φ i).toOrderHom 0
  let e : Fin n → ℕ := fun i ↦ (φ i).toOrderHom 1
  have hse : ∀ i, s i ≤ e i := fun i ↦
    Fin.le_def.1 ((φ i).toOrderHom.monotone (Fin.zero_le _))
  have hek : ∀ i, e i < (k i).len + 1 := fun i ↦ ((φ i).toOrderHom 1).2
  let L : Fin n → ℕ := fun i ↦ if i = j then 2 else if s i < e i then 1 else 0
  have hlen : ∀ i, ((lineThrough j).obj two i).len = if i = j then 2 else 1 := fun i ↦ by
    by_cases h : i = j
    · subst h; simp [lineThrough_obj]
    · simp [lineThrough_obj, h]
  let c : (lineThrough j).obj two ⟶ box L := fun i ↦ SimplexCategory.Hom.mk
    ⟨fun t ↦ ⟨min t (L i), by show _ < L i + 1; omega⟩,
      fun t t' h ↦ Fin.mk_le_mk.2 (min_le_min (Fin.le_def.1 h) le_rfl)⟩
  have hL : ∀ i, (i = j → L i = 2) ∧ (i ≠ j → s i < e i → L i = 1) ∧
      (i ≠ j → ¬ s i < e i → L i = 0) := fun i ↦
    ⟨fun h ↦ if_pos h, fun h h' ↦ (if_neg h).trans (if_pos h'),
      fun h h' ↦ (if_neg h).trans (if_neg h')⟩
  let g : box L ⟶ k := fun i ↦ SimplexCategory.Hom.mk
    ⟨fun t ↦
      ⟨if (t : ℕ) = 0 then s i else if i = j ∧ (t : ℕ) = 1 then e i - 1 else e i, by
      have := hse i; have := hek i; split_ifs <;> omega⟩, fun t t' h ↦ Fin.mk_le_mk.2 (by
      have := hse i
      have := Fin.le_def.1 h
      by_cases hij : i = j
      · subst hij
        simp only [true_and]
        split_ifs <;> simp only [s, e] at * <;> omega
      · simp only [hij, false_and, if_false]
        split_ifs <;> omega)⟩
  have hg : ∀ i, Function.Injective (g i).toOrderHom := fun i t t' h ↦ by
    have hv : (if (t : ℕ) = 0 then s i else if i = j ∧ (t : ℕ) = 1 then e i - 1 else e i) =
        if (t' : ℕ) = 0 then s i else if i = j ∧ (t' : ℕ) = 1 then e i - 1 else e i :=
      congrArg Fin.val h
    have ht : (t : ℕ) < L i + 1 := t.2
    have ht' : (t' : ℕ) < L i + 1 := t'.2
    have := hse i
    refine Fin.ext ?_
    by_cases hij : i = j
    · have := (hL i).1 hij
      subst hij
      simp only [true_and, s, e] at *
      split_ifs at hv <;> omega
    · simp only [hij, false_and, if_false] at hv
      by_cases hlt : s i < e i
      · have := (hL i).2.1 hij hlt
        split_ifs at hv <;> omega
      · have := (hL i).2.2 hij hlt
        omega
  refine ⟨box L, c, g, fun i t ↦ ?_, fun i ↦ ?_, hg, ?_, fun ψ hψ ↦ ?_, fun ξ hξ hφ d ↦ ?_⟩
  · show min ((t : ℕ) + 1) (L i) ≤ min (t : ℕ) (L i) + 1
    omega
  · by_cases h : i = j ∨ s i < e i
    · refine .inl fun t t' ht ↦ Fin.ext ?_
      have : min (t : ℕ) (L i) = min (t' : ℕ) (L i) := congrArg Fin.val ht
      have hl := hlen i
      have := t.2
      have := t'.2
      by_cases hij : i = j
      · have := (hL i).1 hij
        rw [if_pos hij] at hl
        omega
      · have := (hL i).2.1 hij (h.resolve_left hij)
        rw [if_neg hij] at hl
        omega
    · refine .inr ⟨0, fun t ↦ ?_⟩
      show min (t : ℕ) (L i) = _
      have hl := hlen i
      have := t.2
      push Not at h
      have := (hL i).2.2 h.1 (not_lt.2 h.2)
      rw [if_neg h.1] at hl
      split_ifs <;> omega
  · refine funext fun i ↦ SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun t ↦ Fin.ext ?_))
    have hl := hlen i
    have := hse i
    let x := (endsMap ((lineThrough j).obj two) i).toOrderHom t
    show (if min (x : ℕ) (L i) = 0 then s i else
      if i = j ∧ min (x : ℕ) (L i) = 1 then e i - 1 else e i) = _
    have hx : (x : ℕ) = (t : ℕ) * ((lineThrough j).obj two i).len := endsMap_apply _ i t
    rw [hx, hl]
    match t with
    | 0 => simp [s]
    | 1 =>
      by_cases hij : i = j
      · subst hij
        simp [(hL i).1 rfl, e]
      · by_cases hlt : s i < e i
        · simp [hij, (hL i).2.1 hij hlt, e]
        · simp [hij, (hL i).2.2 hij hlt, e, s] at *
          omega
  · refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨j, Finset.mem_univ _, ?_⟩
    · show (if ((ψ i).toOrderHom 1 : ℕ) = 0 then s i else
          if i = j ∧ ((ψ i).toOrderHom 1 : ℕ) = 1 then e i - 1 else e i) -
        (if ((ψ i).toOrderHom 0 : ℕ) = 0 then s i else
          if i = j ∧ ((ψ i).toOrderHom 0 : ℕ) = 1 then e i - 1 else e i) ≤ e i - s i
      have := hse i
      by_cases hij : i = j
      · subst hij; simp only [s, e] at *; split_ifs <;> omega
      · simp only [hij, false_and, if_false]; split_ifs <;> omega
    · show (if ((ψ j).toOrderHom 1 : ℕ) = 0 then s j else
          if j = j ∧ ((ψ j).toOrderHom 1 : ℕ) = 1 then e j - 1 else e j) -
        (if ((ψ j).toOrderHom 0 : ℕ) = 0 then s j else
          if j = j ∧ ((ψ j).toOrderHom 0 : ℕ) = 1 then e j - 1 else e j) < e j - s j
      have := hse j
      have h₁ : ((ψ j).toOrderHom 1 : ℕ) ≤ (ψ j).toOrderHom 0 + 1 := hψ j (0 : Fin 1)
      have h₂ : ((ψ j).toOrderHom 1 : ℕ) < L j + 1 := ((ψ j).toOrderHom 1).2
      have h₃ := Fin.le_def.1 ((ψ j).toOrderHom.monotone (Fin.zero_le (1 : Fin 2)))
      have := (hL j).1 rfl
      simp only [s, e, true_and] at *
      split_ifs <;> omega
  · let ξ' := ξ.obj.hom
    have hle : ∀ i, s i ≤ ((ξ' i).toOrderHom (d i).castSucc : ℕ) ∧
        ((ξ' i).toOrderHom (d i).castSucc : ℕ) ≤ (ξ' i).toOrderHom (d i).succ ∧
        ((ξ' i).toOrderHom (d i).succ : ℕ) ≤ e i := fun i ↦ by
      have h₀ := congrArg (fun f : one n ⟶ k ↦ ((f i).toOrderHom 0 : ℕ)) hφ
      have h₁ := congrArg (fun f : one n ⟶ k ↦ ((f i).toOrderHom 1 : ℕ)) hφ
      exact ⟨h₀.symm.le.trans (Fin.le_def.1 ((ξ' i).toOrderHom.monotone (Fin.zero_le _))),
        Fin.le_def.1 ((ξ' i).toOrderHom.monotone (Fin.castSucc_le_succ _)),
        (Fin.le_def.1 ((ξ' i).toOrderHom.monotone (Fin.le_last _))).trans h₁.le⟩
    have hv : ∀ i, ((cellMap d ≫ ξ') i).toOrderHom 0 = (ξ' i).toOrderHom (d i).castSucc ∧
        ((cellMap d ≫ ξ') i).toOrderHom 1 = (ξ' i).toOrderHom (d i).succ :=
        fun i ↦ ⟨rfl, rfl⟩
    refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨j, Finset.mem_univ _, ?_⟩
    · rw [(hv i).1, (hv i).2]
      have := hle i
      show _ ≤ e i - s i
      omega
    · rw [(hv j).1, (hv j).2]
      have := hle j
      have hskip := hξ j (d j) ⟨1, by show 1 < L j + 1; simp [L]⟩
      have hg₁ : ∀ h : 1 < L j + 1, ((g j).toOrderHom ⟨1, h⟩ : ℕ) = e j - 1 :=
        fun _ ↦ by
        show (if (1 : ℕ) = 0 then s j else if j = j ∧ (1 : ℕ) = 1 then e j - 1 else e j) = _
        simp
      rw [Fin.lt_def, Fin.lt_def, hg₁] at hskip
      show _ < e j - s j
      change ¬ (((ξ' j).toOrderHom (d j).castSucc : ℕ) < e j - 1 ∧
        e j - 1 < ((ξ' j).toOrderHom (d j).succ : ℕ)) at hskip
      simp only [s, e] at *
      omega

/-- A cellular map from the unit cell as an index of its bar construction. -/
def selfIndex {φ : one n ⟶ k} (hφ : IsCellular φ) : BarIndex φ :=
  ⟨⟨Over.mk φ⟩, hφ, (congrArg (· ≫ φ) endsMap_one).trans (Category.id_comp _)⟩

/-- The index of a cellular map from the unit cell is final. -/
theorem isWeakEquivalence_nerve_selfIndex {φ : one n ⟶ k} (hφ : IsCellular φ) (l : (BarIndex φ)ᵒᵖ) :
    IsWeakEquivalence (terminal.from (nerve (StructuredArrow l
      ((Functor.const (Discrete PUnit.{1})).obj (op (selfIndex hφ)))))) := by
  let pt : Discrete PUnit.{1} ⥤ (BarIndex φ)ᵒᵖ := (Functor.const _).obj (op (selfIndex hφ))
  let q : selfIndex hφ ⟶ l.unop := ObjectProperty.homMk ⟨Over.homMk (endsMap l.unop.obj.obj.left)
    l.unop.property.2, fun _ ↦ ⟨rfl, rfl⟩⟩
  let S₀ : StructuredArrow l pt := StructuredArrow.mk (Y := ⟨⟨⟩⟩) q.op
  have hu : ∀ S : StructuredArrow l pt, S₀ = S := fun S ↦ by
    obtain ⟨⟨⟨⟩⟩, ⟨⟨⟩⟩, f⟩ := S
    refine congrArg (fun t : l ⟶ op (selfIndex hφ) ↦
      StructuredArrow.mk (Y := (⟨⟨⟩⟩ : Discrete PUnit.{1})) (T := pt) t) ?_
    exact Quiver.Hom.unop_inj (ObjectProperty.hom_ext _ (InducedWideCategory.Hom.ext
      (Over.OverMorphism.ext (eq_endsMap f.unop.hom.2).symm)))
  exact isWeakEquivalence_terminalFrom_nerve_of_natTrans ((Functor.const _).obj S₀) S₀
    { app := fun S ↦ eqToHom (hu S)
      naturality := fun _ _ _ ↦ StructuredArrow.ext _ _ (Subsingleton.elim _ _) } (𝟙 _)

end MultiSimplex

open MultiSimplex EnMonoidalQuasicategory

variable {n : ℕ} {C : EnMonoidalQuasicategory.{u} n}

namespace EnMonoidalQuasicategory

/-- The property of the lines: their bar colimits are tensor stable. -/
abbrev HasStableLineColimits (C : EnMonoidalQuasicategory.{u} n) : Prop :=
  ∀ (j : Fin n)
    (t : NerveSection (nerveMap (Over.forget ((lineThrough j).obj two)).op) C.diagram),
    t.PreservesCocartesian (MultiSimplex.inert n) → ∀ z,
      SSet.IsColimitCylinder (SSet.uliftFunctor.{u, 0}.map (nerveMap (lineBar j).op) ▷ Δ[1] ≫
        barMap t (endsMap ((lineThrough j).obj two))) z →
      C.IsTensorStable (SSet.uliftFunctor.{u, 0}.map (nerveMap (lineBar j).op) ▷ Δ[1] ≫
        barMap t (endsMap ((lineThrough j).obj two))) z

end EnMonoidalQuasicategory

open EnMonoidalQuasicategory

/-- The bar constructions of composite algebras are tensor stable colimits. -/
theorem IsCompositeAlgebra.exists_isTensorStable_barMap
    (hline : C.HasStableLineColimits)
    (hcells : ∀ {k : MultiSimplex n} (s : NerveSection (nerveMap (Over.forget k).op) C.diagram),
      s.PreservesCocartesian (MultiSimplex.inert n) → ∀ ξ : ActiveOver k,
      (∀ c : Cell ξ.obj.left, ∃ z,
        C.IsTensorStable (barMap s (cellMap c ≫ ξ.obj.hom)) z) →
        C.IsTensorStable (s.cylinderMap (activeCylinder (op ξ.obj)))
          (s.activePush.app (op ⦋0⦌) ⟨ComposableArrows.mk₀ (op ξ)⟩))
    {k : MultiSimplex n} {s : NerveSection (nerveMap (Over.forget k).op) C.diagram}
    (hs : IsCompositeAlgebra s) (halg : s.PreservesCocartesian (MultiSimplex.inert n))
    (φ : one n ⟶ k) :
    ∃ z, C.IsTensorStable (barMap s φ) z := by
  have : SSet.Quasicategory C.underlying := C.isQuasicategory _
  induction hN : totalLength φ using Nat.strong_induction_on generalizing φ with
  | _ N ih =>
    by_cases hbig : ∃ j, ((φ j).toOrderHom 0 : ℕ) + 2 ≤ (φ j).toOrderHom 1
    · obtain ⟨j, hj⟩ := hbig
      obtain ⟨k₀, c, g, hc, hcol, hg, hφ, -, hlt⟩ := exists_split φ j hj
      suffices ∃ z, C.IsTensorStable (barMap s ((endsMap _ ≫ c) ≫ g)) z by rwa [hφ] at this
      obtain ⟨z, H, hH, hz⟩ := hs ((endsMap _ ≫ c) ≫ g)
      have hbar : SSet.IsColimitCylinder (barMap s ((endsMap _ ≫ c) ≫ g)) z :=
        ⟨_, H, hH, hz⟩
      have hinner : ∀ ξ : ActiveOver k, noSkipOver g ξ.obj →
          endsMap ξ.obj.left ≫ ξ.obj.hom = (endsMap _ ≫ c) ≫ g →
          C.IsTensorStable (s.cylinderMap (activeCylinder (op ξ.obj)))
            (s.activePush.app (op ⦋0⦌) ⟨ComposableArrows.mk₀ (op ξ)⟩) :=
        fun ξ hξ hends ↦
        hcells s halg ξ fun d ↦ ih _ (hN ▸ hlt ξ hξ (hends.trans hφ) d) _ rfl
      let t₀ : NerveSection (nerveMap (Over.forget k₀).op) C.diagram :=
        s.pullback (nerveMap (Over.map g).op)
      let t : NerveSection (nerveMap (Over.forget ((lineThrough j).obj two)).op) C.diagram :=
        t₀.pullback (nerveMap (Over.map c).op)
      let w₀ := s.activePush.app (op ⦋0⦌)
        ⟨ComposableArrows.mk₀ (op (⟨Over.mk ((endsMap _ ≫ c) ≫ g)⟩ : ActiveOver k))⟩
      obtain rfl : z = w₀ := by
        let φ₁ := (endsMap _ ≫ c) ≫ g
        let β : BarIndex φ₁ := ⟨⟨Over.mk (spanIncl φ₁)⟩,
          isCellular_of_isInert (isInert_spanIncl φ₁),
          (congrArg (· ≫ spanIncl φ₁) (eq_endsMap (isActive_toSpan φ₁)).symm).trans
            (toSpan_comp φ₁)⟩
        have h₁ : SSet.const z = SSet.const w₀ :=
          (H.h₁.symm.trans (congrArg (SSet.ι₁ ≫ ·) hH)).trans
            (s.ι₁_cylinderMap (barCylinder φ₁) (op ⟨Over.mk φ₁⟩) fun _ ↦ rfl)
        exact (SSet.const_app_vertex_o z _).symm.trans ((ConcreteCategory.congr_hom
          (NatTrans.congr_app h₁ (op ⦋0⦌))
            (⟨ComposableArrows.mk₀ (op β)⟩
              : (SSet.uliftFunctor.{u, 0}.obj _) _⦋0⦌)).trans
              (SSet.const_app_vertex_o w₀ _))
      have key : ∀ G : C.underlying ⟶ C.underlying,
          (∀ ξ : ActiveOver k, noSkipOver g ξ.obj →
            endsMap ξ.obj.left ≫ ξ.obj.hom = (endsMap _ ≫ c) ≫ g →
            SSet.IsColimitCylinder (s.cylinderMap (activeCylinder (op ξ.obj)) ≫ G)
              (G.app _ (s.activePush.app (op ⦋0⦌) ⟨ComposableArrows.mk₀ (op ξ)⟩))) →
          (SSet.IsColimitCylinder (barMap s ((endsMap _ ≫ c) ≫ g) ≫ G) (G.app _ w₀) ↔
            SSet.IsColimitCylinder
              (SSet.uliftFunctor.{u, 0}.map (nerveMap (lineBar j).op) ▷ Δ[1] ≫
              barMap t (endsMap _) ≫ G) (G.app _ w₀)) := fun G hG ↦ by
        have hw : SSet.ι₁ ≫ t₀.cylinderMap (barCylinder (endsMap _ ≫ c)) ≫ G =
            SSet.const (G.app _ w₀) := by
          rw [← Category.assoc, NerveSection.cylinderMap_pullback,
            s.ι₁_cylinderMap _ (op ⟨Over.mk ((endsMap _ ≫ c) ≫ g)⟩) fun _ ↦ rfl,
            SSet.const_comp]
        refine (isColimitCylinder_barMap_pullback_iff s G hg _
          fun ξ hξ ↦ hG ξ hξ.1 hξ.2).trans ?_
        rw [show barMap t (endsMap _) = SSet.uliftFunctor.{u, 0}.map
            (nerveMap (barPostcomp hc (endsMap _)).op) ▷ Δ[1] ≫
              t₀.cylinderMap (barCylinder (endsMap _ ≫ c)) by
          rw [← cylinderMap_barCylinder, NerveSection.cylinderMap_pullback,
            NerveSection.whiskerRight_cylinderMap, ← barCylinder_comp_activeOverMap hc],
          Category.assoc]
        refine Iff.symm ((SSet.IsColimitCylinder.precomp_iff ?_ _ fun H H' ↦
          SSet.coconeSpace_o.isColimitCocone_reindex_final _ (isWeakEquivalence_nerve_lineBar j)
            H H').trans (SSet.IsColimitCylinder.precomp_iff hw _ fun H H' ↦
          SSet.coconeSpace_o.isColimitCocone_reindex_final _
            (isWeakEquivalence_nerve_barPostcomp hc hcol _) H H'))
        rw [Category.assoc, SSet.ι₁_comp_assoc, hw, SSet.comp_const]
      have hl := hline j t (fun e _ he ↦ halg _ (isStronglyCocartesian_forget_op _ _) he) w₀ (by
        have h := (key (𝟙 _) fun ξ hξ he ↦ by simpa using (hinner ξ hξ he).1).1
          (by simpa using hbar)
        simpa using h)
      refine ⟨w₀, hbar, fun i x y G hG ↦ (key G fun ξ hξ he ↦ ?_).2 ?_⟩
      · exact (hinner ξ hξ he).2 i x y G hG
      · have h := hl.2 i x y G hG
        rwa [Category.assoc] at h
    · push Not at hbig
      have hcell : IsCellular φ := fun i t ↦ by
        match t with
        | 0 => exact Nat.lt_succ_iff.1 (hbig i)
      obtain ⟨z, H, hH, hz⟩ := hs φ
      have hbar : SSet.IsColimitCylinder (barMap s φ) z := ⟨_, H, hH, hz⟩
      let β : BarIndex φ := selfIndex hcell
      let pt : Discrete PUnit.{1} ⥤ (BarIndex φ)ᵒᵖ := (Functor.const _).obj (op β)
      have hpt : ∀ l, IsWeakEquivalence (terminal.from (nerve (StructuredArrow l pt))) :=
        isWeakEquivalence_nerve_selfIndex hcell
      refine ⟨z, hbar, fun i x y G hG ↦ ?_⟩
      have hk : SSet.ι₁ ≫ barMap s φ ≫ G = SSet.const (G.app _ z) := by
        rw [← hH, H.h₁_assoc G, SSet.const_comp]
      refine (SSet.IsColimitCylinder.precomp_iff hk (SSet.uliftFunctor.{u, 0}.map (nerveMap pt))
        fun H H' ↦ SSet.coconeSpace_o.isColimitCocone_reindex_final _ hpt H H').1 ?_
      let P := SSet.uliftFunctor.{u, 0}.map (nerveMap pt)
      let K : SSet.Homotopy (P ≫ SSet.ι₀ ≫ barMap s φ ≫ G) (SSet.const (G.app _ z)) :=
        { h := P ▷ Δ[1] ≫ barMap s φ ≫ G
          rel := by ext _ ⟨⟨_, h⟩, _⟩; exact h.elim
          h₀ := by rw [SSet.ι₀_comp_assoc]; rfl
          h₁ := by rw [SSet.ι₁_comp_assoc, hk]; rfl }
      refine (SSet.isColimitCylinder_iff K).2 (SSet.isColimitCocone_ofHomotopy_of_isTerminal
        isTerminalNervePoint _ ⟨ComposableArrows.mk₀ ⟨⟨⟩⟩⟩ ?_)
      let e : ComposableArrows (Over k)ᵒᵖ 1 :=
        ComposableArrows.mk₁ (𝟙 (op (Over.mk φ) : (Over k)ᵒᵖ))
      have he := SSet.isEquivalenceEdge_mk'_app (SSet.isEquivalenceEdge_mk'_app
        (halg e (isStronglyCocartesian_forget_op _ _) (fun i t ↦ rfl))
          (C.diagram.map (endsMap (one n)).op)) G
      refine SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _) ?_ he
      let e' : ComposableArrows (Over k)ᵒᵖ 1 := (nerveMap (barCylinder φ ⋙
        (wideSubcategoryInclusion (activeOver k)).op)).app (op ⦋1⦌)
        (((nerveCylinder.{u} _).app (op ⦋1⦌) ((P ▷ Δ[1]).app (op ⦋1⦌)
          ((SSet.Edge.id (⟨ComposableArrows.mk₀ ⟨⟨⟩⟩⟩ :
            (SSet.uliftFunctor.{u, 0}.obj (nerve (Discrete PUnit.{1}))) _⦋0⦌)).edge,
            SSet.stdSimplex.objMk₁ 1))).down)
      have key : e' = e := ComposableArrows.ext₁ rfl rfl (Quiver.Hom.unop_inj
        (Over.OverMorphism.ext (funext fun l ↦ SimplexCategory.Hom.ext _ _
          (OrderHom.ext _ _ (funext fun t ↦ match t with | 0 => rfl | 1 => rfl)))))
      have aux : ∀ (a : ComposableArrows (Over k)ᵒᵖ 1) (_ : a = e)
          (α : op a.right.unop.left ⟶ op (one n)), IsActive α.unop →
          (C.diagram.map α).app (op ⦋1⦌) (s.app (m := op ⦋1⦌) a) =
            (C.diagram.map (endsMap (one n)).op).app (op ⦋1⦌) (s.app (m := op ⦋1⦌) e) := by
        rintro a rfl α hα
        rw [show α = (endsMap (one n)).op from Quiver.Hom.unop_inj (eq_endsMap hα)]
        rfl
      exact congrArg (G.app (op ⦋1⦌)) (aux e' key _ fun _ ↦ ⟨rfl, rfl⟩).symm

end Canon
