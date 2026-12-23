/-
A∞ categories from gluing maps.
-/
import Canon.Lemmas.StatementNotions.AInfinityCategory.Families
import Canon.Lemmas.StatementNotions.OneBall.Maps

/-!
# A∞ `1`-categories from gluing maps

Gluing maps and product morphisms with the strict laws of an A∞ `1`-category extend to one as soon
as every single embedding of the unit interval acts by a map homotopic to the identity.

## Main results

* `PLBlob.AInfinityCategory.exists_of_homotopy`: the criterion.
* `PLBlob.AInfinityCategory.nonempty_homotopy`: its converse.
* `PLBlob.GluingMap.exists_reassociation`: gluing along the halves of the unit interval is
  associative up to a homeomorphism.
-/

open CategoryTheory MonoidalCategory Set Simplicial
open StatementNotions.ChainPairing

universe w v u

noncomputable section

namespace PLBlob

namespace GluingMap

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {F G : OneBall ⥤ C}

@[simp] theorem padAbove_self (m : GluingMap F G F) (u : ∀ J, 𝟙_ C ⟶ G.obj J) {a b : ℝ}
    (hab : a < b) : GluingMap.padAbove m u hab le_rfl = 𝟙 _ := by
  rw [padAbove, dif_neg (lt_irrefl b)]
  exact F.map_id _

@[simp] theorem padBelow_self (m : GluingMap G F F) (u : ∀ J, 𝟙_ C ⟶ G.obj J) {a b : ℝ}
    (hab : a < b) : GluingMap.padBelow m u le_rfl hab = 𝟙 _ := by
  rw [padBelow, dif_neg (lt_irrefl a)]
  exact F.map_id _

/-- Gluing along the halves of the unit interval is associative up to a homeomorphism. -/
theorem exists_reassociation : ∃ (e : OneBall.unit ⟶ .mk one_half_pos)
    (e' : OneBall.unit ⟶ .mk one_half_lt_one) (k : OneBall.unit ⟶ .unit),
    ∀ {C : Type u} [Category.{v} C] [MonoidalCategory C] {F G H FG GH FGH : OneBall ⥤ C}
      {m : GluingMap F G FG} {m' : GluingMap FG H FGH} {n : GluingMap G H GH}
      {n' : GluingMap F GH FGH}, m.IsNatural → m'.IsNatural → n.IsNatural →
      (∀ {a b c d : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d),
        m hab hbc ▷ _ ≫ m' (hab.trans hbc) hcd =
          (α_ _ _ _).hom ≫ _ ◁ n hbc hcd ≫ n' hab (hbc.trans hcd)) →
      (((F.map e ⊗ₘ G.map e') ≫ m _ _) ▷ _ ≫ (FG.map e ⊗ₘ H.map e') ≫ m' _ _) ≫ FGH.map k =
        (α_ _ _ _).hom ≫ _ ◁ ((G.map e ⊗ₘ H.map e') ≫ n _ _) ≫
          (F.map e ⊗ₘ GH.map e') ≫ n' _ _ := by
  obtain ⟨e, he⟩ := OneBall.exists_lowerHalf
  obtain ⟨e', he'⟩ := OneBall.exists_upperHalf
  have h3 : (1 / 2 : ℝ) < 3 / 4 := by norm_num
  have h4 : (3 / 4 : ℝ) < 1 := by norm_num
  obtain ⟨k, hk⟩ := OneBall.exists_reassociation
  obtain ⟨k', k₃, hk', hk₃⟩ := OneBall.exists_restrict one_half_pos one_half_lt_one
    (one_half_pos.trans h3) h4 k (((hk _).2.2 le_rfl).trans (by norm_num))
  have hk1 (p : Icc (0 : ℝ) (1 / 2)) (h : (p : ℝ) ≤ 1 / 4) : (k'.1 p : ℝ) = 2 * p :=
    (hk' p ⟨p, p.2.1, p.2.2.trans one_half_lt_one.le⟩ rfl).trans ((hk _).1 h)
  have hk2 (p : Icc (0 : ℝ) (1 / 2)) (h : 1 / 4 ≤ (p : ℝ)) : (k'.1 p : ℝ) = p + 1 / 4 :=
    (hk' p ⟨p, p.2.1, p.2.2.trans one_half_lt_one.le⟩ rfl).trans ((hk _).2.1 h p.2.2)
  obtain ⟨k₁, k₂, hk₁, hk₂⟩ := OneBall.exists_restrict one_half_pos one_half_lt_one one_half_pos h3
    (e ≫ k') ((hk1 _ ((he _).trans_le (by norm_num))).trans
      ((congrArg (2 * ·) (he _)).trans (by norm_num)))
  obtain ⟨f, g, hf, hg⟩ := OneBall.exists_restrict one_half_pos one_half_lt_one h3 h4 e'
    ((he' _).trans (by norm_num))
  have e1 : e ≫ k₁ = e := OneBall.hom_ext fun x : Icc (0 : ℝ) 1 => Subtype.ext <| by
    let u : Icc (0 : ℝ) 1 := ⟨x / 2, by linarith [x.2.1], by linarith [x.2.2]⟩
    have h : (e.1 u : ℝ) = x / 2 / 2 := he u
    refine (hk₁ (e.1 x) u (he x)).trans ((hk1 (e.1 u) (by linarith [x.2.2])).trans ?_)
    rw [h, he x]
    ring
  have e2 : e' ≫ k₂ = e ≫ f := OneBall.hom_ext fun x : Icc (0 : ℝ) 1 => Subtype.ext <| by
    let u : Icc (0 : ℝ) 1 := ⟨x / 2, by linarith [x.2.1], by linarith [x.2.2]⟩
    let v : Icc (0 : ℝ) 1 := ⟨(x + 1) / 2, by linarith [x.2.1], by linarith [x.2.2]⟩
    have h : (e.1 v : ℝ) = (x + 1) / 2 / 2 := he v
    have h' : (e'.1 u : ℝ) = (x / 2 + 1) / 2 := he' u
    refine (hk₂ (e'.1 x) v (he' x)).trans ((hk2 (e.1 v) (by linarith [x.2.1])).trans ?_)
    refine Eq.trans ?_ (hf (e.1 x) u (he x)).symm
    rw [h, h']
    ring
  have e3 : e' ≫ k₃ = e' ≫ g := OneBall.hom_ext fun x : Icc (0 : ℝ) 1 => Subtype.ext <| by
    let v : Icc (0 : ℝ) 1 := ⟨(x + 1) / 2, by linarith [x.2.1], by linarith [x.2.2]⟩
    exact (hk₃ (e'.1 x) v (he' x)).trans (((hk v).2.2 (e'.1 x |>.2.1.trans_eq (he' x))).trans
      ((he' v).symm.trans (hg (e'.1 x) v (he' x)).symm))
  refine ⟨e, e', k, fun hm hm' hn h => ?_⟩
  rw [Category.assoc, Category.assoc, hm' one_half_pos one_half_lt_one _ h4 k' k₃ k hk' hk₃,
    tensorHom_comp_tensorHom_assoc, whiskerRight_comp_tensorHom_assoc, Category.assoc,
    ← Functor.map_comp, ← Functor.map_comp,
    hm one_half_pos one_half_lt_one _ h3 k₁ k₂ (e ≫ k') hk₁ hk₂, tensorHom_comp_tensorHom_assoc,
    ← Functor.map_comp, ← Functor.map_comp, e1, e2, e3, ← tensorHom_comp_whiskerRight_assoc, h,
    associator_naturality_assoc, whiskerLeft_comp_tensorHom_assoc, Category.assoc,
    hn one_half_pos one_half_lt_one _ h4 f g e' hf hg, tensorHom_comp_tensorHom_assoc,
    ← Functor.map_comp, ← Functor.map_comp, tensorHom_comp_whiskerLeft_assoc]

end GluingMap

namespace AInfinityCategory

variable {K : Type w} [CommRing K] {Obj : Type}
  {hom : Obj → Obj → OneBall ⥤ ChainComplex (ModuleCat.{w} K) ℕ}

/-- Gluing maps and product morphisms with the strict laws are those of an A∞ `1`-category if every
single embedding of the unit interval acts by a map homotopic to the identity. -/
theorem exists_of_homotopy (comp : ∀ x y z, GluingMap (hom x y) (hom y z) (hom x z))
    (comp_natural : ∀ x y z, GluingMap.IsNatural (comp x y z))
    (comp_assoc : ∀ (x y z t : Obj) {a b c d : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d),
      comp x y z hab hbc ▷ _ ≫ comp x z t (hab.trans hbc) hcd =
        (α_ _ _ _).hom ≫ _ ◁ comp y z t hbc hcd ≫ comp x y t hab (hbc.trans hcd))
    (product : ∀ (x : Obj) (J : OneBall), 𝟙_ _ ⟶ (hom x x).obj J)
    (product_map : ∀ (x : Obj) {J J' : OneBall} (f : J ⟶ J'),
      product x J ≫ (hom x x).map f = product x J')
    (product_comp : ∀ (x : Obj) {a b c : ℝ} (hab : a < b) (hbc : b < c),
      (λ_ _).inv ≫ (product x _ ⊗ₘ product x _) ≫ comp x x x hab hbc = product x _)
    (h : ∀ (x y : Obj) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
      (f : OneBall.unit ⟶ .mk hab), Nonempty (Homotopy ((hom x y).map f ≫
        GluingMap.padAbove (comp x y y) (product y) hab hb ≫
          GluingMap.padBelow (comp x x y) (product x) ha (hab.trans_le hb)) (𝟙 _))) :
    ∃ A : AInfinityCategory hom, A.comp = comp ∧ A.product = product := by
  have key (x y : Obj) := exists_families (T := ∅)
    (D := Σ p : {p : ℝ × ℝ // 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 1}, OneBall.unit ⟶ .mk p.2.2.1)
    (fun d => d.2) (fun d => (hom x y).map d.2 ≫
      GluingMap.padAbove (comp x y y) (product y) d.1.2.2.1 d.1.2.2.2 ≫
        GluingMap.padBelow (comp x x y) (product x) d.1.2.1 (d.1.2.2.1.trans_le d.1.2.2.2))
    (fun d => h x y d.1.2.1 d.1.2.2.1 d.1.2.2.2 d.2) fun ⟨p, f⟩ ⟨q, g⟩ hfg => by
      obtain rfl : p = q :=
        Subtype.ext (congrArg (fun J => J.1.toProd) (OneBall.eq_of_forall_eq hfg))
      obtain rfl : f = g := OneBall.hom_ext fun x => Subtype.ext (hfg x)
      rfl
  choose families coherent vertex using key
  have one (x y : Obj) : vertexChain K 1 ▷ _ ≫ families x y = (λ_ _).hom := by
    refine (vertex x y 1 ⟨⟨(0, 1), le_rfl, zero_lt_one, le_rfl⟩, 𝟙 _⟩ fun _ _ => rfl).trans ?_
    simp
  exact ⟨{ comp, comp_natural, comp_assoc, product, product_map, product_comp, families
           families_coherent := coherent
           families_vertex x y φ a b ha hab hb f hf := vertex x y φ ⟨⟨(a, b), ha, hab, hb⟩, f⟩ hf
           families_below x y z _ _ _ f := actsOnPart_of_vertex f (one x y) (one x z) _
           families_above x y z _ _ _ f := actsOnPart_of_vertex f (one y z) (one x z) _ }, rfl, rfl⟩

variable (A : AInfinityCategory hom)

/-- The identity of the unit interval acts as the identity. -/
theorem vertexChain_one_families (x y : Obj) :
    vertexChain K 1 ▷ _ ≫ A.families x y = (λ_ _).hom :=
  (A.families_vertex x y 1 le_rfl zero_lt_one le_rfl (𝟙 _) fun _ _ => rfl).trans (by simp)

/-- Every single embedding of the unit interval acts by a map homotopic to the identity. -/
theorem nonempty_homotopy (x y : Obj) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (f : OneBall.unit ⟶ .mk hab) : Nonempty (Homotopy ((hom x y).map f ≫
      GluingMap.padAbove (A.comp x y y) (A.product y) hab hb ≫
        GluingMap.padBelow (A.comp x x y) (A.product x) ha (hab.trans_le hb)) (𝟙 _)) :=
  have ⟨φ, hφ⟩ := exists_embedding (T := ∅) hab ha hb f fun _ h => h.elim
  nonempty_homotopy_of_vertex (A.vertexChain_one_families x y)
    (A.families_vertex x y φ ha hab hb f hφ)

end AInfinityCategory

end PLBlob

end
