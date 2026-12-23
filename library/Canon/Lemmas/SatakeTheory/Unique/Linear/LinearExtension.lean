import Canon.Lemmas.InfinityCat.SubcomplexGlue
import Canon.Lemmas.SatakeTheory.Unique.Linear.DoubledFamily
import Canon.Lemmas.SatakeTheory.Unique.Linear.DoubledFibre
import Canon.Lemmas.SatakeTheory.Unique.Linear.LegExtension
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.SplitActions

/-!
# Extension of linear maps from a section

Let `p : T ⟶ nerve FactorisationOperad` have doublings for a section `o`, and let the fibres of `q`
over tuples be the products of those over the colours.  A map from `T` to the total space of `q`
that is linear for the base colours is determined by its restrictions to the base colours and to
the section, and so are families of such maps.

## Main definitions

* `SatakeTheory.BesideBase.baseOperators`: the operators between tuples of base colours.
* `SatakeTheory.BesideBase.linearArrows`: the arrows whose transports a linear map keeps.

## Main results

* `SatakeTheory.BesideBase.HasDoubling.exists_extension`
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat LanglandsStatement

noncomputable section

namespace SatakeTheory

section

variable {J O : Type w} [Category.{0} J] [Category.{0} O] {M : SSet.{w}} {q : M ⟶ nerve O}

/-- Maps extend from the leaves of the stars of a family of transformations that split the fibres
at their start. -/
theorem SplitsFibre.isStablyExtendable_desc (hq : IsCoCartesianFibration q) {n : ℕ} {F : J ⥤ O}
    {G : Fin n → (J ⥤ O)} {α : ∀ i, F ⟶ G i} (h : ∀ Y, SplitsFibre q fun i => (α i).app Y)
    {g : Star.{w} n ⊗ nerve J ⟶ nerve O}
    (hg : lift (SSet.const (Star.centre n)) (𝟙 _) ≫ g = nerveMap F)
    (hα : ∀ i, Star.alongRay g i = nerveHomotopy (α i)) (z : (nerve J) _⦋0⦌) :
    IsStablyExtendable q (Star.points Star.leaf) Set.univ (lift (𝟙 _) (SSet.const z) ≫ g) := by
  have hv : ∀ x, (lift (𝟙 _) (SSet.const z) ≫ g).app (op ⦋0⦌) x =
      (lift (SSet.const x) (𝟙 _) ≫ g).app _ z := fun x =>
    (congrArg (fun y => g.app _ (x, y)) (const_app_zero z x)).trans
      (congrArg (fun y => g.app _ (y, z)) (const_app_zero x z)).symm
  refine (h (nerveEquiv z)).isStablyExtendable hq ((hv _).trans ?_) (fun i => (hv _).trans ?_)
    fun i => ?_
  · rw [hg]
    exact ComposableArrows.ext₀ rfl
  · rw [← Star.ι₁_alongRay, hα, ι₁_nerveHomotopy]
    exact ComposableArrows.ext₀ rfl
  · refine Eq.trans ?_ (FieldTheoryResults.DefectTriple.nerveHomotopy_component (α i) z)
    rw [← hα, Star.component_alongRay]
    exact congrArg (fun y => g.app (op ⦋1⦌) ((Star.rayEdge i).edge, y))
      (InfinityCat.const_app_one z (Star.rayEdge i).edge)

end

namespace BesideBase

/-- The operators between tuples of base colours. -/
def baseOperators : (nerve FactorisationOperad.{w}).Subcomplex :=
  InfinityCat.fullSubcomplex _ {X | ∀ a, ((X.obj 0).colour a).isHecke = false}

/-- Transformations of functors that keep base colours keep the operators between them. -/
theorem nerveHomotopy_mem_baseOperators {F G : FactorisationOperad.{w} ⥤ FactorisationOperad.{w}}
    (α : F ⟶ G)
    (hF : ∀ X : FactorisationOperad.{w}, (∀ a, (X.colour a).isHecke = false) →
      ∀ a, ((F.obj X).colour a).isHecke = false)
    (hG : ∀ X : FactorisationOperad.{w}, (∀ a, (X.colour a).isHecke = false) →
      ∀ a, ((G.obj X).colour a).isHecke = false) {d : SimplexCategoryᵒᵖ}
    {x : (nerve FactorisationOperad.{w}).obj d} (hx : x ∈ baseOperators.obj d)
    (s : (Δ[1] : SSet.{w}).obj d) : (nerveHomotopy α).app d (x, s) ∈ baseOperators.obj d := by
  have key : ∀ (t : Fin 2) (X : FactorisationOperad.{w}), (∀ a, (X.colour a).isHecke = false) →
      ∀ a, (((transformationFunctor α).obj (t, X)).colour a).isHecke = false :=
    Fin.forall_fin_two.2 ⟨hF, hG⟩
  exact fun v => key _ _ (hx v)

variable {T A : SSet.{w}} {p : T ⟶ nerve FactorisationOperad.{w}}
  {o : nerve FactorisationOperad.{w} ⟶ T} {q : A ⟶ nerve FactorisationOperad.{w}}

variable (p o) in
/-- The part over base colours and a section. -/
abbrev keptPart : T.Subcomplex := baseOperators.preimage p ⊔ Subcomplex.range o

/-- Transports along transformations of functors that keep base colours keep this part. -/
theorem mem_keptPart_of_isUnitalTransport
    {F G : FactorisationOperad.{w} ⥤ FactorisationOperad.{w}} {α : F ⟶ G}
    (hF : ∀ X : FactorisationOperad.{w}, (∀ a, (X.colour a).isHecke = false) →
      ∀ a, ((F.obj X).colour a).isHecke = false)
    (hG : ∀ X : FactorisationOperad.{w}, (∀ a, (X.colour a).isHecke = false) →
      ∀ a, ((G.obj X).colour a).isHecke = false) {h : T ⊗ Δ[1] ⟶ T}
    (H : IsUnitalTransport p o α h) {d : SimplexCategoryᵒᵖ} {t : T.obj d}
    (ht : t ∈ (keptPart p o).obj d) (s : (Δ[1] : SSet.{w}).obj d) :
    h.app d (t, s) ∈ (keptPart p o).obj d := by
  rcases ht with ht | ⟨x, rfl⟩
  · refine Or.inl (show p.app d _ ∈ baseOperators.obj d from Set.mem_of_eq_of_mem ?_
      (nerveHomotopy_mem_baseOperators α hF hG ht s))
    exact congrArg (fun f : T ⊗ Δ[1] ⟶ nerve FactorisationOperad.{w} => f.app d (t, s)) H.comp_proj
  · exact Or.inr ⟨(nerveHomotopy α).app d (x, s),
      (congrArg (fun f : nerve FactorisationOperad.{w} ⊗ Δ[1] ⟶ T => f.app d (x, s))
        H.section_comp).symm⟩

/-- The arrows that forget the base colours beside a tuple, or all others, or let them act. -/
def linearArrows : Set ((nerve FactorisationOperad.{w}) _⦋1⦌) :=
  {e | ∃ X, e = ComposableArrows.mk₁ (keepBase.app X) ∨
    e = ComposableArrows.mk₁ (keepSelf.app X) ∨ e = ComposableArrows.mk₁ (actBase.app X)}

/-- The edges of transports along a transformation lie over its components. -/
theorem app_component_of_isUnitalTransport
    {F G : FactorisationOperad.{w} ⥤ FactorisationOperad.{w}} {α : F ⟶ G} {h : T ⊗ Δ[1] ⟶ T}
    (H : IsUnitalTransport p o α h) (t : T _⦋0⦌) :
    p.app _ (SSet.yonedaEquiv (lift (SSet.const t) (𝟙 Δ[1]) ≫ h)) =
      ComposableArrows.mk₁ (α.app (nerveEquiv (p.app _ t))) := by
  rw [← FieldTheoryResults.DefectTriple.nerveHomotopy_component, ← SSet.yonedaEquiv_comp, Category.assoc,
    H.comp_proj, lift_whiskerRight_assoc, const_comp]

/-- **Linear maps extend from a section.** -/
theorem HasDoubling.exists_extension (hT : HasDoubling p o) (hq : IsCoCartesianFibration q)
    (hA : ∀ Y : FactorisationOperad.{w}, SplitsFibre q (positionMap Y)) {Q : SSet.{w}}
    {Q₀ : Q.Subcomplex} (f : ((keptPart p o).unionProd Q₀ : SSet.{w}) ⟶ A)
    (hf : f ≫ q = ((keptPart p o).unionProd Q₀).ι ≫ fst _ _ ≫ p)
    (hlin : ∀ e v h, IsCoCartesianEdge p e → p.app _ e ∈ linearArrows →
      IsCoCartesianEdge q (f.app _ ⟨(e, Q.σ 0 v), h⟩)) :
    ∃ F : T ⊗ Q ⟶ A, ((keptPart p o).unionProd Q₀).ι ≫ F = f ∧ F ≫ q = fst _ _ ≫ p := by
  obtain ⟨h₁, h₂, m, hh₁, hh₂, hm, h₀, m₀, h₂₁, m₁⟩ := hT
  let h : Fin 2 → (T ⊗ Δ[1] ⟶ T) := ![h₁, h₂]
  have hh : ∀ i, IsUnitalTransport p o (keep i) (h i) := Fin.forall_fin_two.2 ⟨hh₁, hh₂⟩
  have hs : ∀ i, ι₀ ≫ h i = ι₀ ≫ h₁ := Fin.forall_fin_two.2 ⟨rfl, h₀⟩
  let K := (keptPart p o).unionProd Q₀
  let g := Star.desc (nerveMap withBase.{w}) (fun i => nerveHomotopy (keep i)) fun i =>
    ι₀_nerveHomotopy (keep i)
  have hg₀ : lift (SSet.const (Star.centre 2)) (𝟙 _) ≫ g = nerveMap withBase :=
    Star.centre_desc _ _ _
  have hg : ∀ i, Star.alongRay g i = nerveHomotopy (keep i) := Star.ray_desc _ _ _
  let H (h : T ⊗ Δ[1] ⟶ T) : (T ⊗ Q) ⊗ Δ[1] ⟶ T ⊗ Q :=
    lift (fst _ _ ▷ Δ[1] ≫ h) (fst _ _ ≫ snd _ _)
  have hH₀ : ∀ {h b}, ι₀ ≫ h = b → ι₀ ≫ H h = b ▷ Q := fun {h b} hb =>
    CartesianMonoidalCategory.hom_ext _ _ (by simp [H, ← hb, ι₀_comp_assoc]) (by simp [H])
  have hH₁ : ∀ {h b}, ι₁ ≫ h = b → ι₁ ≫ H h = b ▷ Q := fun {h b} hb =>
    CartesianMonoidalCategory.hom_ext _ _ (by simp [H, ← hb, ι₁_comp_assoc]) (by simp [H])
  have hK : ∀ {h : T ⊗ Δ[1] ⟶ T}, (∀ {d} {t : T.obj d} (_ : t ∈ (keptPart p o).obj d) s,
      h.app d (t, s) ∈ (keptPart p o).obj d) → Subcomplex.range (K.ι ▷ Δ[1] ≫ H h) ≤ K := by
    rintro h hh d _ ⟨⟨⟨⟨t, v⟩, hk⟩, s⟩, rfl⟩
    refine (Subcomplex.mem_unionProd_iff _ _ _).2 (((Subcomplex.mem_unionProd_iff _ _ _).1 hk).imp
      (fun h => h) fun ht => hh ht s)
  have hap : (ι₀ ≫ h₁) ≫ p = p ≫ nerveMap withBase := by
    rw [Category.assoc, hh₁.comp_proj, ι₀_comp_assoc, ι₀_nerveHomotopy]
  have hHp : ∀ {F G : FactorisationOperad.{w} ⥤ FactorisationOperad.{w}} {α : F ⟶ G} {h},
      IsUnitalTransport p o α h → H h ≫ fst _ _ ≫ p = (fst T Q ≫ p) ▷ Δ[1] ≫ nerveHomotopy α :=
    fun hα => by
      rw [lift_fst_assoc, Category.assoc, hα.comp_proj, comp_whiskerRight_assoc]
  have hbase : ∀ X : FactorisationOperad.{w}, (∀ a, (X.colour a).isHecke = false) →
      ∀ a, ((withBase.obj X).colour a).isHecke = false := fun X hX a =>
    Bool.eq_false_of_not_eq_true fun h => nomatch (hX _).symm.trans (isHecke_doubledTuple.1 h).2
  have hpart : ∀ (i : Fin 2) (X : FactorisationOperad.{w}), (∀ a, (X.colour a).isHecke = false) →
      ∀ a, (((part i).obj X).colour a).isHecke = false :=
    Fin.forall_fin_two.2 ⟨fun _ _ _ => rfl, fun _ h => h⟩
  have he : ∀ i, Subcomplex.range (ι₁ ≫ H (h i)) ≤ K := Fin.forall_fin_two.2 ⟨by
      rintro d _ ⟨⟨t, v⟩, rfl⟩
      refine (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr (Or.inl ?_))
      have e : (ι₁ ≫ h₁) ≫ p = p ≫ nerveMap forgetKinds := by
        rw [Category.assoc, hh₁.comp_proj, ι₁_comp_assoc, ι₁_nerveHomotopy]
      exact show p.app d _ ∈ baseOperators.obj d from Set.mem_of_eq_of_mem (congrArg
        (fun f : T ⟶ nerve FactorisationOperad.{w} => f.app d t) e) fun _ _ => rfl, by
      rintro d _ ⟨⟨t, v⟩, rfl⟩
      refine (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr (Or.inr ⟨p.app d t, ?_⟩))
      exact (congrArg (fun f : T ⟶ T => f.app d t) h₂₁).symm⟩
  have hcoc : ∀ {F G : FactorisationOperad.{w} ⥤ FactorisationOperad.{w}} {α : F ⟶ G} {h}
      (_ : IsUnitalTransport p o α h) (_ : ∀ X, ComposableArrows.mk₁ (α.app X) ∈ linearArrows)
      {b : (K : SSet.{w}) ⊗ Δ[1] ⟶ K} (_ : b ≫ K.ι = K.ι ▷ Δ[1] ≫ H h) k,
      IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ b ≫ f)) := by
    intro F G α h hα hα' b hb k
    rw [← Category.assoc, SSet.yonedaEquiv_comp]
    have e : (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ b)).1 =
        (SSet.yonedaEquiv (lift (SSet.const k.1.1) (𝟙 Δ[1]) ≫ h), Q.σ 0 k.1.2) := by
      have e₁ : lift (SSet.const k) (𝟙 Δ[1]) ≫ K.ι ▷ Δ[1] ≫ H h =
          lift (lift (SSet.const k.1.1) (𝟙 Δ[1]) ≫ h) (SSet.const k.1.2) := by
        simp only [H, comp_lift, lift_whiskerRight_assoc, whiskerRight_fst_assoc, lift_fst_assoc,
          const_comp]
        rfl
      refine (congrArg SSet.yonedaEquiv ((Category.assoc _ b K.ι).trans ((congrArg _ hb).trans
        e₁))).trans (Prod.ext rfl ?_)
      exact InfinityCat.const_app_one (A := Δ[1]) _ _
    generalize SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ b) = x at e ⊢
    obtain ⟨x, hx⟩ := x
    obtain rfl : x = _ := e
    exact hlin _ _ hx (hα.isCoCartesianEdge _) (app_component_of_isUnitalTransport hα _ ▸ hα' _)
  refine exists_extension_of_legs hq (g := g) (K := K) (c := fst _ _ ≫ p) (r := fst _ _ ≫ p)
    (s := (ι₀ ≫ h₁) ▷ Q) (h := fun i => H (h i)) (m := H m)
    (SplitsFibre.isStablyExtendable_desc hq (splitsFibre_keep hq hA) hg₀ hg)
    (fun i => hH₀ (hs i)) ?_ (fun i => ?_) (e := fun i => Subcomplex.lift _ (he i))
    (fun i => (Subcomplex.lift_ι _ _).symm)
    (a := fun i =>
      Subcomplex.lift _ (hK (mem_keptPart_of_isUnitalTransport hbase (hpart i) (hh i))))
    (fun i => Subcomplex.lift_ι _ _) (hH₀ m₀)
    ((hH₁ m₁).trans (MonoidalCategory.id_whiskerRight _ _))
    (b := Subcomplex.lift _ (hK (mem_keptPart_of_isUnitalTransport hbase (fun _ h => h) hm)))
    (Subcomplex.lift_ι _ _) f hf ?_ ?_
  · rw [whiskerRight_fst_assoc, hap, Category.assoc, hg₀]
  · rw [hg]
    exact hHp (hh i)
  · exact Fin.forall_fin_two.2 ⟨hcoc (hh 0) (fun X => ⟨X, Or.inl rfl⟩) (Subcomplex.lift_ι _ _),
      hcoc (hh 1) (fun X => ⟨X, Or.inr (Or.inl rfl)⟩) (Subcomplex.lift_ι _ _)⟩
  · exact hcoc hm (fun X => ⟨X, Or.inr (Or.inr rfl)⟩) (Subcomplex.lift_ι _ _)

end BesideBase

end SatakeTheory

end
