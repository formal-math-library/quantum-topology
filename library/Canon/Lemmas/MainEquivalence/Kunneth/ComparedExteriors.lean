import Canon.Lemmas.MainEquivalence.Action.ExteriorAdjoint

/-!
# Exterior products along equivalences

Let functors of two variables agree along equivalences of their targets and of one variable.  Then
comparisons of exterior products for one of them are comparisons for the other, and they have the
same universal arrows.

## Main results

* `CategoryTheory.ExteriorProduct.isUniversalArrowTo_arrow_of_unit`: universal arrows from units.
* `CategoryTheory.ExteriorProduct.exists_comparison_preimage`: the comparisons.
* `CategoryTheory.ExteriorProduct.isUniversalArrowTo_arrow_of_equivalence`: universal arrows.
-/

noncomputable section

namespace CategoryTheory.ExteriorProduct

section

variable {T D₀ D₁ C₀ C₁ : Type*} [Category* T] [Category* D₀] [Category* D₁] [Category* C₀]
  [Category* C₁] {p : T ⥤ D₀ ⥤ D₁} {q : T ⥤ C₀ ⥤ C₁} {c₀ : D₀ ⥤ C₀} {c₁ : D₁ ⥤ C₁}
  {κ : p ⋙ (Functor.whiskeringRight _ _ _).obj c₁ ≅ q ⋙ (Functor.whiskeringLeft _ _ _).obj c₀}

/-- If exterior products of units are universal, then so are those of universal arrows. -/
theorem isUniversalArrowTo_arrow_of_unit {e₀ : C₀ ⥤ D₀} (adj : e₀ ⊣ c₀) {X : C₀} {N : T}
    (h : c₁.IsUniversalArrowTo (arrow κ (adj.unit.app X) N)) {L : D₀} {η : X ⟶ c₀.obj L}
    (hη : c₀.IsUniversalArrowTo η) : c₁.IsUniversalArrowTo (arrow κ η N) := by
  obtain ⟨j, rfl⟩ : ∃ j : e₀.obj X ⟶ L, adj.unit.app X ≫ c₀.map j = η :=
    (adj.isUniversalArrowTo_unit X L).2 η
  have : IsIso j := isIso_of_coyoneda_map_bijective j fun W => by
    refine (Function.Bijective.of_comp_iff' (adj.isUniversalArrowTo_unit X W) _).1 ?_
    exact (congrArg Function.Bijective (funext fun x => (Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (c₀.map_comp j x).symm))).mp (hη W)
  rw [← arrow_comp_map_map]
  exact (Functor.IsUniversalArrowTo.postcomp_iff _ _).2 h

end

variable {T D₀ D₁ C₀ C₁ C₀' C₁' : Type*} [Category* T] [Category* D₀] [Category* D₁]
  [Category* C₀] [Category* C₁] [Category* C₀'] [Category* C₁'] {p : T ⥤ D₀ ⥤ D₁}
  {q : T ⥤ C₀ ⥤ C₁} {c₀ : D₀ ⥤ C₀} {c₁ : D₁ ⥤ C₁} {q' : T ⥤ C₀' ⥤ C₁'} {b₀ : C₀ ⥤ C₀'}
  {b₁ : C₁ ⥤ C₁'}
  (θ : q ⋙ (Functor.whiskeringRight _ _ _).obj b₁ ≅ q' ⋙ (Functor.whiskeringLeft _ _ _).obj b₀)
  {c₀' : D₀ ⥤ C₀'} {c₁' : D₁ ⥤ C₁'} (i₀ : c₀ ⋙ b₀ ≅ c₀') (i₁ : c₁ ⋙ b₁ ≅ c₁')
  (κ' : p ⋙ (Functor.whiskeringRight _ _ _).obj c₁' ≅ q' ⋙ (Functor.whiskeringLeft _ _ _).obj c₀')

/-- **Comparisons of exterior products** are given along equivalences. -/
theorem exists_comparison_preimage [b₁.Full] [b₁.Faithful] :
    ∃ κ : p ⋙ (Functor.whiskeringRight _ _ _).obj c₁ ≅ q ⋙ (Functor.whiskeringLeft _ _ _).obj c₀,
      ∀ N L, b₁.map ((κ.inv.app N).app L) ≫ i₁.hom.app _ = (θ.hom.app N).app (c₀.obj L) ≫
        (q'.obj N).map (i₀.hom.app L) ≫ (κ'.inv.app N).app L := by
  let e : (p ⋙ (Functor.whiskeringRight _ _ _).obj c₁) ⋙ (Functor.whiskeringRight _ _ _).obj b₁ ≅
      (q ⋙ (Functor.whiskeringLeft _ _ _).obj c₀) ⋙ (Functor.whiskeringRight _ _ _).obj b₁ :=
    Functor.isoWhiskerLeft p ((Functor.whiskeringRight _ _ _).mapIso i₁) ≪≫ κ' ≪≫
      Functor.isoWhiskerLeft q' ((Functor.whiskeringLeft _ _ _).mapIso i₀.symm) ≪≫
        Functor.isoWhiskerRight θ.symm ((Functor.whiskeringLeft _ _ _).obj c₀)
  let F := (Functor.FullyFaithful.ofFullyFaithful b₁).whiskeringRight D₀
  refine ⟨(F.whiskeringRight T).preimageIso e, fun N L => ?_⟩
  have h := congrArg (fun t => (t.app N).app L) ((F.whiskeringRight T).map_preimage e.inv)
  refine (congrArg (· ≫ i₁.hom.app _) h).trans ?_
  simp [e]

include θ i₀ i₁ in
/-- **Universal arrows from exterior products** are seen along equivalences. -/
theorem isUniversalArrowTo_arrow_of_equivalence [b₀.IsEquivalence] [b₁.IsEquivalence]
    (h : ∀ (κ : p ⋙ (Functor.whiskeringRight _ _ _).obj c₁ ≅
        q ⋙ (Functor.whiskeringLeft _ _ _).obj c₀) {X L} {η : X ⟶ c₀.obj L},
      c₀.IsUniversalArrowTo η → ∀ N, c₁.IsUniversalArrowTo (arrow κ η N))
    {X : C₀'} {L : D₀} {η : X ⟶ c₀'.obj L} (hη : c₀'.IsUniversalArrowTo η) (N : T) :
    c₁'.IsUniversalArrowTo (arrow κ' η N) := by
  obtain ⟨κ, hκ⟩ := exists_comparison_preimage θ i₀ i₁ κ'
  let X' := b₀.objPreimage X
  let j : b₀.obj X' ≅ X := b₀.objObjPreimageIso X
  let ζ : X' ⟶ c₀.obj L := b₀.preimage (j.hom ≫ η ≫ i₀.inv.app L)
  have hζ' : b₀.map ζ ≫ i₀.hom.app L = j.hom ≫ η := by simp [ζ]
  have hζ : c₀.IsUniversalArrowTo ζ := by
    refine (Functor.IsUniversalArrowTo.map_equivalence_iff (K := b₀) (U := 𝟭 _)
      (i₀ ≪≫ c₀'.leftUnitor.symm) ζ).1 ?_
    have e : b₀.map ζ ≫ (i₀ ≪≫ c₀'.leftUnitor.symm).hom.app L = j.hom ≫ η := by simp [hζ']
    rw [e]
    exact (Functor.IsUniversalArrowTo.precomp_iff j.hom η).2 hη
  have h₁ := (Functor.IsUniversalArrowTo.map_equivalence_iff (K := b₁) (U := 𝟭 _)
    (i₁ ≪≫ c₁'.leftUnitor.symm) (arrow κ ζ N)).2 (h κ hζ N)
  have e : b₁.map (arrow κ ζ N) ≫ (i₁ ≪≫ c₁'.leftUnitor.symm).hom.app _ =
      ((θ.app N).hom.app X' ≫ (q'.obj N).map j.hom) ≫ arrow κ' η N := by
    have n := (θ.hom.app N).naturality ζ
    have m := congrArg (q'.obj N).map hζ'
    simp only [Functor.comp_obj, Functor.comp_map, Functor.whiskeringRight_obj_obj,
      Functor.whiskeringLeft_obj_obj, Functor.map_comp] at n m
    simp [arrow, hκ, reassoc_of% n, reassoc_of% m]
  rw [e] at h₁
  exact (Functor.IsUniversalArrowTo.precomp_iff _ _).1 h₁

end CategoryTheory.ExteriorProduct
