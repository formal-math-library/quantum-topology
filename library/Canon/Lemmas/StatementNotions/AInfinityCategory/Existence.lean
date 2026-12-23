/-
A∞ modules from gluing maps.
-/
import Canon.Lemmas.StatementNotions.AInfinityCategory.Category
import Canon.StatementNotions.AInfinityCategoryModule

/-!
# Modules over A∞ `1`-categories from gluing maps

Gluing maps with the strict laws of a module over an A∞ `1`-category extend to one as soon as every
single embedding of the unit interval that fixes the marked end acts by a map homotopic to the
identity.

## Main results

* `PLBlob.AInfinityCategory.exists_rightModule_of_homotopy`,
  `PLBlob.AInfinityCategory.exists_leftModule_of_homotopy`: the criterion.
* `PLBlob.AInfinityCategory.RightModule.nonempty_homotopy`,
  `PLBlob.AInfinityCategory.LeftModule.nonempty_homotopy`: its converse.
-/

open CategoryTheory MonoidalCategory Set Simplicial
open StatementNotions.ChainPairing

universe w

noncomputable section

namespace PLBlob.AInfinityCategory

variable {K : Type w} [CommRing K] {Obj : Type}
  {hom : Obj → Obj → OneBall ⥤ ChainComplex (ModuleCat.{w} K) ℕ} (A : AInfinityCategory hom)

/-- An action of the category on the right with the strict laws is that of a right module if every
single embedding of the unit interval that fixes `0` acts by a map homotopic to the identity. -/
theorem exists_rightModule_of_homotopy {M : Obj → OneBall ⥤ ChainComplex (ModuleCat.{w} K) ℕ}
    (act : ∀ x y, GluingMap (M x) (hom x y) (M y))
    (act_natural : ∀ x y, GluingMap.IsNatural (act x y))
    (act_assoc : ∀ (x y z : Obj) {a b c d : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d),
      act x y hab hbc ▷ _ ≫ act y z (hab.trans hbc) hcd =
        (α_ _ _ _).hom ≫ _ ◁ A.comp x y z hbc hcd ≫ act x z hab (hbc.trans hcd))
    (h : ∀ (x : Obj) {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1) (f : OneBall.unit ⟶ .mk hb),
      Nonempty (Homotopy ((M x).map f ≫ GluingMap.padAbove (act x x) (A.product x) hb hb')
        (𝟙 _))) : ∃ R : A.RightModule M, R.act = act := by
  have key (x : Obj) := exists_families (T := {0})
    (D := Σ p : {b : ℝ // 0 < b ∧ b ≤ 1}, OneBall.unit ⟶ .mk p.2.1) (fun d => d.2)
    (fun d => (M x).map d.2 ≫ GluingMap.padAbove (act x x) (A.product x) d.1.2.1 d.1.2.2)
    (fun d => h x d.1.2.1 d.1.2.2 d.2) fun ⟨p, f⟩ ⟨q, g⟩ hfg => by
      obtain rfl : p = q := Subtype.ext (congrArg (fun J => J.1.snd) (OneBall.eq_of_forall_eq hfg))
      obtain rfl : f = g := OneBall.hom_ext fun x => Subtype.ext (hfg x)
      rfl
  choose families coherent vertex using key
  have one (x : Obj) : vertexChain K 1 ▷ _ ≫ families x = (λ_ _).hom :=
    (vertex x 1 ⟨⟨1, zero_lt_one, le_rfl⟩, 𝟙 _⟩ fun _ _ => rfl).trans (by simp)
  exact ⟨{ act, act_natural, act_assoc, families
           families_coherent := coherent
           families_vertex x φ b hb hb' f hf := vertex x φ ⟨⟨b, hb, hb'⟩, f⟩ hf
           families_below x y _ _ _ f := actsOnPart_of_vertex f (one x) (one y) _
           families_above x y _ _ _ f :=
            actsOnPart_of_vertex f (A.vertexChain_one_families x y) (one y) _ }, rfl⟩

/-- An action of the category on the left with the strict laws is that of a left module if every
single embedding of the unit interval that fixes `1` acts by a map homotopic to the identity. -/
theorem exists_leftModule_of_homotopy {N : Obj → OneBall ⥤ ChainComplex (ModuleCat.{w} K) ℕ}
    (act : ∀ x y, GluingMap (hom x y) (N y) (N x))
    (act_natural : ∀ x y, GluingMap.IsNatural (act x y))
    (act_assoc : ∀ (x y z : Obj) {a b c d : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d),
      A.comp x y z hab hbc ▷ _ ≫ act x z (hab.trans hbc) hcd =
        (α_ _ _ _).hom ≫ _ ◁ act y z hbc hcd ≫ act x y hab (hbc.trans hcd))
    (h : ∀ (x : Obj) {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) (f : OneBall.unit ⟶ .mk ha'),
      Nonempty (Homotopy ((N x).map f ≫ GluingMap.padBelow (act x x) (A.product x) ha ha')
        (𝟙 _))) : ∃ L : A.LeftModule N, L.act = act := by
  have key (x : Obj) := exists_families (T := {1})
    (D := Σ p : {a : ℝ // 0 ≤ a ∧ a < 1}, OneBall.unit ⟶ .mk p.2.2) (fun d => d.2)
    (fun d => (N x).map d.2 ≫ GluingMap.padBelow (act x x) (A.product x) d.1.2.1 d.1.2.2)
    (fun d => h x d.1.2.1 d.1.2.2 d.2) fun ⟨p, f⟩ ⟨q, g⟩ hfg => by
      obtain rfl : p = q := Subtype.ext (congrArg (fun J => J.1.fst) (OneBall.eq_of_forall_eq hfg))
      obtain rfl : f = g := OneBall.hom_ext fun x => Subtype.ext (hfg x)
      rfl
  choose families coherent vertex using key
  have one (x : Obj) : vertexChain K 1 ▷ _ ≫ families x = (λ_ _).hom :=
    (vertex x 1 ⟨⟨0, le_rfl, zero_lt_one⟩, 𝟙 _⟩ fun _ _ => rfl).trans (by simp)
  exact ⟨{ act, act_natural, act_assoc, families
           families_coherent := coherent
           families_vertex x φ a ha ha' f hf := vertex x φ ⟨⟨a, ha, ha'⟩, f⟩ hf
           families_below x y _ _ _ f :=
            actsOnPart_of_vertex f (A.vertexChain_one_families x y) (one x) _
           families_above x y _ _ _ f := actsOnPart_of_vertex f (one y) (one x) _ }, rfl⟩

variable {A}

/-- The identity of the unit interval acts as the identity on a right module. -/
theorem RightModule.vertexChain_one_families
    {M : Obj → OneBall ⥤ ChainComplex (ModuleCat.{w} K) ℕ} (R : A.RightModule M) (x : Obj) :
    vertexChain K 1 ▷ _ ≫ R.families x = (λ_ _).hom :=
  (R.families_vertex x 1 zero_lt_one le_rfl (𝟙 _) fun _ _ => rfl).trans (by simp)

/-- Every single embedding of the unit interval that fixes `0` acts on a right module by a map
homotopic to the identity. -/
theorem RightModule.nonempty_homotopy {M : Obj → OneBall ⥤ ChainComplex (ModuleCat.{w} K) ℕ}
    (R : A.RightModule M) (x : Obj) {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1)
    (f : OneBall.unit ⟶ .mk hb) : Nonempty (Homotopy ((M x).map f ≫
      GluingMap.padAbove (R.act x x) (A.product x) hb hb') (𝟙 _)) := by
  obtain ⟨φ, hφ⟩ := exists_embedding (T := {0}) hb le_rfl hb' f fun y (hy : y = 0) => by
    subst hy
    exact congrArg Subtype.val (OneBall.map_first f)
  exact nonempty_homotopy_of_vertex (R.vertexChain_one_families x)
    (R.families_vertex x φ hb hb' f hφ)

/-- The identity of the unit interval acts as the identity on a left module. -/
theorem LeftModule.vertexChain_one_families
    {N : Obj → OneBall ⥤ ChainComplex (ModuleCat.{w} K) ℕ} (L : A.LeftModule N) (x : Obj) :
    vertexChain K 1 ▷ _ ≫ L.families x = (λ_ _).hom :=
  (L.families_vertex x 1 le_rfl zero_lt_one (𝟙 _) fun _ _ => rfl).trans (by simp)

/-- Every single embedding of the unit interval that fixes `1` acts on a left module by a map
homotopic to the identity. -/
theorem LeftModule.nonempty_homotopy {N : Obj → OneBall ⥤ ChainComplex (ModuleCat.{w} K) ℕ}
    (L : A.LeftModule N) (x : Obj) {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1)
    (f : OneBall.unit ⟶ .mk ha') : Nonempty (Homotopy ((N x).map f ≫
      GluingMap.padBelow (L.act x x) (A.product x) ha ha') (𝟙 _)) := by
  obtain ⟨φ, hφ⟩ := exists_embedding (T := {1}) ha' ha le_rfl f fun y (hy : y = 1) => by
    subst hy
    exact congrArg Subtype.val (OneBall.map_last f)
  exact nonempty_homotopy_of_vertex (L.vertexChain_one_families x)
    (L.families_vertex x φ ha ha' f hφ)

end PLBlob.AInfinityCategory

end
