import Canon.Lemmas.InfinityCat.EquivalencePreimage
import Canon.Lemmas.InfinityCat.FullyFaithfulOntoFull
import Canon.Lemmas.SatakeTheory.Unique.Cobar.MapsExtending
import Canon.Lemmas.SatakeTheory.Unique.Linear.LinearExtension

/-!
# Linear maps and their values on a section

Let `T` be a family over the factorisation operad with doublings for a section.  The maps from `T`
to a family over the operad that are given over base colours restrict to the section; on those
that are linear this restriction is a trivial fibration onto the full subcategory of its values.

## Main definitions

* `SatakeTheory.BesideBase.atSection`: the restriction to the section.
* `SatakeTheory.BesideBase.linearMaps`: the maps that are linear for the base colours.

## Main results

* `SatakeTheory.BesideBase.exists_trivialFibration_atSection`
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat LanglandsStatement

noncomputable section

namespace SatakeTheory.BesideBase

variable {T A : SSet.{w}} {p : T ⟶ nerve FactorisationOperad.{w}}
  {o : nerve FactorisationOperad.{w} ⟶ T} (ho : o ≫ p = 𝟙 _) {q : A ⟶ nerve FactorisationOperad.{w}}
  {j : (baseOperators.preimage p : SSet.{w}) ⟶ A}

/-- A section, over base colours. -/
def baseSection : (baseOperators.{w} : SSet.{w}) ⟶ baseOperators.preimage p :=
  Subcomplex.lift (baseOperators.ι ≫ o) (by
    rintro d _ ⟨x, rfl⟩
    exact show p.app d (o.app d x.1) ∈ baseOperators.obj d from Set.mem_of_eq_of_mem (congrArg
      (fun f : nerve FactorisationOperad.{w} ⟶ nerve FactorisationOperad => f.app d x.1) ho) x.2)

/-- The restriction of maps to a section. -/
def atSection : MapsExtending (baseOperators.preimage p).ι p q j ⟶
    MapsExtending baseOperators.ι (𝟙 _) q (baseSection ho ≫ j) :=
  MapsExtending.lift (o ▷ _ ≫ MapsExtending.family _ p q j)
    (by rw [Category.assoc, MapsExtending.family_comp, whiskerRight_fst_assoc, ho])
    (by
      have e : baseOperators.ι ≫ o = baseSection ho ≫ (baseOperators.preimage p).ι :=
        (Subcomplex.lift_ι _ _).symm
      rw [← comp_whiskerRight_assoc, e, comp_whiskerRight_assoc, MapsExtending.family_base,
        whiskerRight_fst_assoc])

variable (p q j) in
/-- The maps that keep the universal edges over linear arrows. -/
def linearMaps : Set ((MapsExtending (baseOperators.preimage p).ι p q j) _⦋0⦌) :=
  {y | ∀ e, IsCoCartesianEdge p e → p.app _ e ∈ linearArrows →
    IsCoCartesianEdge q ((MapsExtending.family _ p q j).app _ (e,
      (MapsExtending (baseOperators.preimage p).ι p q j).σ 0 y))}

/-- A map is linear if it keeps the universal edges over linear arrows. -/
theorem vertex_mem_linearMaps_iff {Ξ : T ⟶ A} (hΞ : Ξ ≫ q = p)
    (hΞj : (baseOperators.preimage p).ι ≫ Ξ = j) :
    MapsExtending.vertex Ξ hΞ hΞj ∈ linearMaps p q j ↔
      ∀ e, IsCoCartesianEdge p e → p.app _ e ∈ linearArrows → IsCoCartesianEdge q (Ξ.app _ e) := by
  have key : ∀ e, (MapsExtending.family _ p q j).app _ (e, (MapsExtending
      (baseOperators.preimage p).ι p q j).σ 0 (MapsExtending.vertex Ξ hΞ hΞj)) = Ξ.app _ e :=
    fun e => (congrArg (fun y => (MapsExtending.family _ p q j).app _ (e, y))
      (InfinityCat.const_app_one _ e).symm).trans
        (congrArg (fun f : T ⊗ T ⟶ A => f.app _ (e, e)) (MapsExtending.whiskerLeft_const Ξ hΞ hΞj))
  exact forall_congr' fun e => by rw [key]

/-- **Families of linear maps extend with their values on a section.** -/
theorem exists_lift_atSection (hT : HasDoubling p o) (hq : IsCoCartesianFibration q)
    (hA : ∀ Y : FactorisationOperad.{w}, SplitsFibre q (positionMap Y)) {Q : SSet.{w}}
    {Q₀ : Q.Subcomplex} (hQ₀ : ∀ v : Q _⦋0⦌, v ∈ Q₀.obj _)
    (c : (Q₀ : SSet.{w}) ⟶ MapsExtending (baseOperators.preimage p).ι p q j)
    (hc : ∀ v, c.app _ v ∈ linearMaps p q j)
    (b : Q ⟶ MapsExtending baseOperators.ι (𝟙 _) q (baseSection ho ≫ j))
    (hcb : c ≫ atSection ho = Q₀.ι ≫ b) :
    ∃ l : Q ⟶ MapsExtending (baseOperators.preimage p).ι p q j,
      Q₀.ι ≫ l = c ∧ l ≫ atSection ho = b := by
  let B := baseOperators.preimage p
  let N := nerve FactorisationOperad.{w}
  let C : T ⊗ (Q₀ : SSet.{w}) ⟶ A := T ◁ c ≫ MapsExtending.family _ p q j
  let D : N ⊗ Q ⟶ A := N ◁ b ≫ MapsExtending.family _ _ q _
  have hCB : B.ι ▷ _ ≫ C = fst _ _ ≫ j := by
    rw [← whisker_exchange_assoc, MapsExtending.family_base, whiskerLeft_fst_assoc]
  have hDB : baseOperators.ι ▷ _ ≫ D = fst _ _ ≫ baseSection ho ≫ j := by
    rw [← whisker_exchange_assoc, MapsExtending.family_base, whiskerLeft_fst_assoc]
  have hs : N ◁ atSection ho ≫ MapsExtending.family _ _ q _ =
      o ▷ _ ≫ MapsExtending.family _ p q j := MapsExtending.whiskerLeft_lift _ _ _
  have hCD : o ▷ _ ≫ C = N ◁ Q₀.ι ≫ D := by
    rw [← whisker_exchange_assoc, ← hs, ← MonoidalCategory.whiskerLeft_comp_assoc, hcb,
      MonoidalCategory.whiskerLeft_comp_assoc]
  -- the values are glued
  let S₁ := B.preimage (fst T Q)
  let S₂ := (Subcomplex.range o).preimage (fst T Q)
  let S₃ := Q₀.preimage (snd T Q)
  have ho' : ∀ {d} (n : N.obj d), p.app d (o.app d n) = n := fun {d} n =>
    congrArg (fun f : N ⟶ N => f.app d n) ho
  obtain ⟨f₁₂, h₁, h₂⟩ := exists_glue S₁ S₂ (S₁ ⊔ S₂) le_rfl
    (Subcomplex.lift (S₁.ι ≫ fst T Q) (by rintro d _ ⟨x, rfl⟩; exact x.2) ≫ j)
    (S₂.ι ≫ p ▷ Q ≫ D) (by
      rintro d ⟨t, v⟩ ht ⟨n, hn⟩
      obtain rfl : o.app d n = t := hn
      have hn : n ∈ baseOperators.obj d := Set.mem_of_eq_of_mem (ho' n).symm ht
      exact (congrArg (fun f : (baseOperators : SSet.{w}) ⊗ Q ⟶ A => f.app d (⟨n, hn⟩, v))
        hDB).symm.trans (congrArg (fun n => D.app d (n, v)) (ho' n)).symm)
  obtain ⟨f, h₁₂, h₃⟩ := exists_glue (S₁ ⊔ S₂) S₃ ((keptPart p o).unionProd Q₀) (by
      rintro d ⟨t, v⟩ h
      exact ((Subcomplex.mem_unionProd_iff _ _ _).1 h).symm) f₁₂
    (lift (S₃.ι ≫ fst T Q) (Subcomplex.lift (S₃.ι ≫ snd T Q) (by rintro d _ ⟨x, rfl⟩; exact x.2))
      ≫ C) (by
      rintro d ⟨t, v⟩ ht hv
      obtain h | ⟨n, hn⟩ := id ht
      · exact (h₁ d (t, v) ht h).trans (congrArg (fun f : (B : SSet.{w}) ⊗ (Q₀ : SSet.{w}) ⟶ A =>
          f.app d (⟨t, h⟩, ⟨v, hv⟩)) hCB).symm
      · obtain rfl : o.app d n = t := hn
        exact (h₂ d (_, v) ht ⟨n, rfl⟩).trans ((congrArg (fun n => D.app d (n, v)) (ho' n)).trans
          (congrArg (fun f : N ⊗ (Q₀ : SSet.{w}) ⟶ A => f.app d (n, ⟨v, hv⟩)) hCD).symm))
  have hf₁ : ∀ {d} {t : T.obj d} (v : Q.obj d) (ht : t ∈ B.obj d) h, f.app d ⟨(t, v), h⟩ =
      j.app d ⟨t, ht⟩ := fun {d t} v ht h =>
    (h₁₂ d (t, v) h (Or.inl ht)).trans (h₁ d (t, v) _ ht)
  have hf₂ : ∀ {d} (n : N.obj d) (v : Q.obj d) h, f.app d ⟨(o.app d n, v), h⟩ = D.app d (n, v) :=
    fun {d} n v h => (h₁₂ d (_, v) h (Or.inr ⟨n, rfl⟩)).trans ((h₂ d (_, v) _ ⟨n, rfl⟩).trans
      (congrArg (fun n => D.app d (n, v)) (ho' n)))
  have hf₃ : ∀ {d} {t : T.obj d} {v : Q.obj d} (hv : v ∈ Q₀.obj d) h, f.app d ⟨(t, v), h⟩ =
      C.app d (t, ⟨v, hv⟩) := fun {d t v} hv h => h₃ d (t, v) h hv
  have hCq : C ≫ q = fst _ _ ≫ p := by
    rw [Category.assoc, MapsExtending.family_comp, whiskerLeft_fst_assoc]
  have hDq : D ≫ q = fst _ _ := by
    rw [Category.assoc, MapsExtending.family_comp, Category.comp_id, whiskerLeft_fst]
  obtain ⟨F, hF, hFq⟩ := hT.exists_extension hq hA f (by
      ext d ⟨⟨t, v⟩, h⟩
      change q.app d (f.app d _) = p.app d t
      obtain hv | ht | ⟨n, rfl⟩ := (Subcomplex.mem_unionProd_iff _ _ _).1 h
      · rw [hf₃ hv]
        exact congrArg (fun f : T ⊗ (Q₀ : SSet.{w}) ⟶ N => f.app d (t, ⟨v, hv⟩)) hCq
      · let s := (Q₀ : SSet.{w}).map (SimplexCategory.const d.unop ⦋0⦌ 0).op
          ⟨Q.map (SimplexCategory.const ⦋0⦌ d.unop 0).op v, hQ₀ _⟩
        rw [hf₁ v ht]
        exact (congrArg (fun f : (B : SSet.{w}) ⊗ (Q₀ : SSet.{w}) ⟶ A =>
          q.app d (f.app d (⟨t, ht⟩, s))) hCB).symm.trans
            (congrArg (fun f : T ⊗ (Q₀ : SSet.{w}) ⟶ N => f.app d (t, s)) hCq)
      · rw [hf₂]
        exact (congrArg (fun f : N ⊗ Q ⟶ N => f.app d (n, v)) hDq).trans (ho' n).symm)
    fun e v h he he' => by
      have hv : Q.σ 0 v ∈ Q₀.obj (op ⦋1⦌) := Q₀.map (SimplexCategory.σ 0).op (hQ₀ v)
      rw [hf₃ hv h]
      exact (congrArg (fun y => IsCoCartesianEdge q ((MapsExtending.family _ p q j).app _ (e, y)))
        (σ_naturality_apply c 0 ⟨v, hQ₀ v⟩)).mpr (hc ⟨v, hQ₀ v⟩ e he he')
  have hFv : ∀ {d} (x : (T ⊗ Q).obj d) h, F.app d x = f.app d ⟨x, h⟩ := fun {d} x h =>
    congrArg (fun f : ((keptPart p o).unionProd Q₀ : SSet.{w}) ⟶ A => f.app d ⟨x, h⟩) hF
  refine ⟨MapsExtending.lift F hFq ?_, MapsExtending.hom_ext ?_, MapsExtending.hom_ext ?_⟩
  · ext d ⟨t, v⟩
    have h : (t.1, v) ∈ ((keptPart p o).unionProd Q₀).obj d :=
      (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr (Or.inl t.2))
    exact (hFv _ h).trans (hf₁ v t.2 h)
  · rw [MonoidalCategory.whiskerLeft_comp_assoc, MapsExtending.whiskerLeft_lift]
    ext d ⟨t, v⟩
    have h : (t, v.1) ∈ ((keptPart p o).unionProd Q₀).obj d :=
      (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl v.2)
    exact (hFv _ h).trans (hf₃ v.2 h)
  · rw [MonoidalCategory.whiskerLeft_comp_assoc, hs, whisker_exchange_assoc,
      MapsExtending.whiskerLeft_lift]
    ext d ⟨n, v⟩
    have h : (o.app d n, v) ∈ ((keptPart p o).unionProd Q₀).obj d :=
      (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr (Or.inr ⟨n, rfl⟩))
    exact (hFv _ h).trans (hf₂ n v h)

/-- **Linear maps are determined by their values on a section**: restriction to the section is a
trivial fibration onto the full subcategory of its values. -/
theorem exists_trivialFibration_atSection (hT : HasDoubling p o) (hq : IsCoCartesianFibration q)
    (hA : ∀ Y : FactorisationOperad.{w}, SplitsFibre q (positionMap Y)) :
    ∃ g : (InfinityCat.fullSubcomplex _ (linearMaps p q j) : SSet.{w}) ⟶
        (InfinityCat.fullSubcomplex _ ((atSection ho).app _ '' linearMaps p q j) : SSet.{w}),
      g ≫ (InfinityCat.fullSubcomplex _ _).ι =
          (InfinityCat.fullSubcomplex _ _).ι ≫ atSection ho ∧
        (MorphismProperty.monomorphisms SSet.{w}).rlp g := by
  refine ⟨InfinityCat.fullMap (atSection ho) fun _ => Set.mem_image_of_mem _,
    InfinityCat.fullMap_ι _ _, ?_⟩
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨m⟩
  refine ⟨fun {c b} sq => ?_⟩
  obtain _ | m := m
  · obtain ⟨y, hy, hyb⟩ := (vertex_mem_fullSubcomplex_iff _).1 (SSet.yonedaEquiv b).2
    refine ⟨⟨SSet.yonedaEquiv.symm ⟨y, (vertex_mem_fullSubcomplex_iff _).2 hy⟩, ?_, ?_⟩⟩
    · ext
    · exact SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans ((congrArg _
        (Equiv.apply_symm_apply _ _)).trans (Subtype.ext hyb)))
  · obtain ⟨l, hl, hlb⟩ := exists_lift_atSection ho hT hq hA (Q := Δ[m + 1]) (Q₀ := ∂Δ[m + 1])
      (fun v => (boundary_obj_eq_univ 0 (m + 1)).symm ▸ trivial)
      (c ≫ (InfinityCat.fullSubcomplex _ _).ι)
      (fun v => (vertex_mem_fullSubcomplex_iff _).1 (c.app _ v).2)
      (b ≫ (InfinityCat.fullSubcomplex _ _).ι) (congrArg (· ≫ (InfinityCat.fullSubcomplex _ _).ι)
        sq.w)
    have hlm : ∀ v, l.app _ v ∈ linearMaps p q j := fun v => by
      have hv : v ∈ (∂Δ[m + 1] : (Δ[m + 1] : SSet.{w}).Subcomplex).obj (op ⦋0⦌) :=
        (boundary_obj_eq_univ 0 (m + 1)).symm ▸ trivial
      exact Set.mem_of_eq_of_mem (congrArg (fun f : (∂Δ[m + 1] : SSet.{w}) ⟶ _ =>
        f.app _ ⟨v, hv⟩) hl) ((vertex_mem_fullSubcomplex_iff _).1 (c.app _ ⟨v, hv⟩).2)
    refine ⟨⟨Subcomplex.lift l (range_le_fullSubcomplex l hlm), ?_, ?_⟩⟩
    · rw [← cancel_mono (InfinityCat.fullSubcomplex _ _).ι]
      exact hl
    · rw [← cancel_mono (InfinityCat.fullSubcomplex _ _).ι]
      exact hlb

end SatakeTheory.BesideBase

end
