import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.HomCongr
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Objects that act as copowers

Let `F` be a functor of two variables and `q b : O ⟶ K` arrows.  We say that `K` acts as a copower
of `O` if for every object `H` with a coproduct `S` of copies of itself, one for each `b`, the
arrows `F (H, q b)` come from arrows `F (S, O) ⟶ F (H, K)`, and every such arrow is couniversal
among the arrows out of values `F (G, O)`.  This is the case for exterior products of sheaves if the
global sections of `K` are a copower of those of the structure sheaf `O`.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*,
Proposition 3.10.

## Main definitions and results

* `SatakeTheory.ActsAsCopower`: the property.
* `SatakeTheory.ActsAsCopower.of_equiv`: its invariance.
* `SatakeTheory.ActsAsCopower.of_iso`, `SatakeTheory.ActsAsCopower.comp_iff`,
  `SatakeTheory.ActsAsCopower.of_unit_iso`, `SatakeTheory.ActsAsCopower.prod_comp`: special cases.
* `SatakeTheory.actsAsCopower_tensor`: tensor products of values of two monoidal functors.
-/

open CategoryTheory Limits MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace SatakeTheory

variable {C C' D D' E E' : Type*} [Category* C] [Category* C'] [Category* D] [Category* D']
  [Category* E] [Category* E']

/-- **The object `K` acts as a copower of `O`** by the arrows `q b`: there are arrows from the value
of `F` at a copower of `H` and `O` to that at `H` and `K` that extend these, and they are
couniversal. -/
def ActsAsCopower (F : C × D ⥤ E) {O K : D} {B : Type*} (q : B → (O ⟶ K)) : Prop :=
  ∀ ⦃H S : C⦄ ⦃i : B → (H ⟶ S)⦄, Nonempty (IsColimit (Cofan.mk S i)) →
    (∃ e : F.obj (S, O) ⟶ F.obj (H, K),
      ∀ b, F.map (Prod.mkHom (i b) (𝟙 O)) ≫ e = F.map (Prod.mkHom (𝟙 H) (q b))) ∧
    ∀ e : F.obj (S, O) ⟶ F.obj (H, K),
      (∀ b, F.map (Prod.mkHom (i b) (𝟙 O)) ≫ e = F.map (Prod.mkHom (𝟙 H) (q b))) →
        ∀ G, Function.Bijective fun t : G ⟶ S => F.map (Prod.mkHom t (𝟙 O)) ≫ e

namespace ActsAsCopower

variable {F : C × D ⥤ E} {O K : D} {B : Type*} {q : B → (O ⟶ K)}

/-- **Natural bijections of the arrows** keep the property. -/
theorem of_equiv (h : ActsAsCopower F q) {F' : C' × D' ⥤ E'} {O' K' : D'} {q' : B → (O' ⟶ K')}
    {P : C' ⥤ C} [P.IsEquivalence]
    (φ : ∀ S H, (F'.obj (S, O') ⟶ F'.obj (H, K')) ≃ (F.obj (P.obj S, O) ⟶ F.obj (P.obj H, K)))
    (hφ : ∀ {G S H : C'} (t : G ⟶ S) (e : F'.obj (S, O') ⟶ F'.obj (H, K')),
      φ G H (F'.map (Prod.mkHom t (𝟙 O')) ≫ e) = F.map (Prod.mkHom (P.map t) (𝟙 O)) ≫ φ S H e)
    (hq : ∀ H b, φ H H (F'.map (Prod.mkHom (𝟙 H) (q' b))) = F.map (Prod.mkHom (𝟙 _) (q b))) :
    ActsAsCopower F' q' := by
  intro H S i ⟨hi⟩
  obtain ⟨⟨e, he⟩, h⟩ := h ⟨isColimitCofanMkObjOfIsColimit P _ i hi⟩
  have hb (e : F'.obj (S, O') ⟶ F'.obj (H, K')) (b) :
      F'.map (Prod.mkHom (i b) (𝟙 O')) ≫ e = F'.map (Prod.mkHom (𝟙 H) (q' b)) ↔
        F.map (Prod.mkHom (P.map (i b)) (𝟙 O)) ≫ φ S H e = F.map (Prod.mkHom (𝟙 _) (q b)) := by
    rw [← hφ, ← hq, (φ H H).injective.eq_iff]
  refine ⟨⟨(φ S H).symm e, fun b => (hb _ b).2 ?_⟩, fun e he G => ?_⟩
  · rw [Equiv.apply_symm_apply]
    exact he b
  · have hP : Function.Bijective (P.map : (G ⟶ S) → _) := ⟨P.map_injective, P.map_surjective⟩
    refine (Function.Bijective.of_comp_iff' (φ G H).bijective _).1 ((congrArg Function.Bijective
      (funext fun t => (hφ t e).symm)).mp ((h (φ S H e) (fun b => (hb e b).1 (he b)) _).comp hP))

/-- Isomorphic functors. -/
theorem of_iso (h : ActsAsCopower F q) {F' : C × D ⥤ E} (α : F ≅ F') : ActsAsCopower F' q :=
  h.of_equiv (P := 𝟭 C) (fun S H => ((α.app (S, O)).homCongr (α.app (H, K))).symm)
    (fun t e => by simp [Iso.homCongr]) fun H b => by simp [Iso.homCongr]

/-- Functors followed by a fully faithful one. -/
theorem comp_iff (J : E ⥤ E') [J.Full] [J.Faithful] :
    ActsAsCopower (F ⋙ J) q ↔ ActsAsCopower F q := by
  let φ (X Y : E) : (X ⟶ Y) ≃ (J.obj X ⟶ J.obj Y) :=
    (Functor.FullyFaithful.ofFullyFaithful J).homEquiv
  refine ⟨fun h => h.of_equiv (P := 𝟭 C) (fun _ _ => φ _ _) (fun t e => J.map_comp _ _)
    fun _ _ => rfl, fun h => h.of_equiv (P := 𝟭 C) (fun _ _ => (φ _ _).symm) (fun t e => ?_)
      fun _ _ => (φ _ _).symm_apply_apply _⟩
  rw [Equiv.symm_apply_eq]
  simp [φ]

/-- Arrows out of an isomorphic object. -/
theorem of_unit_iso (h : ActsAsCopower F q) {O' : D} (j : O' ≅ O) :
    ActsAsCopower F fun b => j.hom ≫ q b :=
  h.of_equiv (P := 𝟭 C) (fun S _ => (F.mapIso ((Iso.refl S).prod j)).homFromEquiv)
    (fun t e => by simp [← F.map_comp_assoc, Prod.mkHom]) fun H b => by
      simp [← F.map_comp, Prod.mkHom]

/-- Functors restricted along functors of both variables, of which the first one is an
equivalence. -/
theorem prod_comp {P : C' ⥤ C} [P.IsEquivalence] {P' : D' ⥤ D} {O' K' : D'} {q : B → (O' ⟶ K')}
    (h : ActsAsCopower F fun b => P'.map (q b)) : ActsAsCopower (P.prod P' ⋙ F) q :=
  h.of_equiv (P := P) (fun _ _ => Equiv.refl _) (fun t e => by simp [Prod.mkHom])
    fun H b => by simp [Prod.mkHom]

end ActsAsCopower

section Monoidal

variable {M : Type*} [Category* M] [MonoidalCategory M] [MonoidalCategory D] {P : C ⥤ M}
  {R : M ⥤ C} (adj : P ⊣ R) {P' : D ⥤ M} [P'.Monoidal] {K : D} {B : Type*} {v : B → (𝟙_ D ⟶ K)}

/-- **Tensor products of values of two functors**, the second of which is monoidal: the first one
has a right adjoint whose values at these tensor products are copowers. -/
theorem actsAsCopower_tensor (h : ∀ N, Nonempty (IsColimit (Cofan.mk (R.obj (P.obj N ⊗ P'.obj K))
      fun b => adj.homEquiv N _ ((ρ_ _).inv ≫ P.obj N ◁ (ε P' ≫ P'.map (v b)))))) :
    ActsAsCopower (P.prod P' ⋙ tensor M) v := by
  intro H S i ⟨hi⟩
  obtain ⟨hH⟩ := h H
  let j : S ≅ R.obj (P.obj H ⊗ P'.obj K) := hi.coconePointUniqueUpToIso hH
  have hj (b) : i b ≫ j.hom = adj.homEquiv H _ ((ρ_ _).inv ≫ P.obj H ◁ (ε P' ≫ P'.map (v b))) :=
    hi.comp_coconePointUniqueUpToIso_hom hH ⟨b⟩
  let r (G : C) : P.obj G ⊗ P'.obj (𝟙_ D) ≅ P.obj G :=
    whiskerLeftIso _ (Functor.Monoidal.εIso P').symm ≪≫ ρ_ _
  have hr {G G' : C} (t : G ⟶ G') : P.map t ▷ P'.obj (𝟙_ D) ≫ (r G').hom = (r G).hom ≫ P.map t := by
    simp [r, ← whisker_exchange_assoc]
  have key {G : C} (t : G ⟶ S) : P.map t ▷ P'.obj (𝟙_ D) ≫ (r S).hom ≫
      (adj.homEquiv _ _).symm j.hom = (r G).hom ≫ (adj.homEquiv _ _).symm (t ≫ j.hom) := by
    rw [reassoc_of% hr, adj.homEquiv_naturality_left_symm]
  have he (b : B) : (P.prod P' ⋙ tensor M).map (Prod.mkHom (i b) (𝟙 _)) ≫ (r S).hom ≫
      (adj.homEquiv _ _).symm j.hom =
        (P.prod P' ⋙ tensor M).map (Prod.mkHom (𝟙 H) (v b)) := by
    have := key (i b)
    rw [hj, Equiv.symm_apply_apply] at this
    simpa [r, Prod.mkHom] using this
  refine ⟨⟨_, he⟩, fun e h G => ?_⟩
  obtain rfl : e = (r S).hom ≫ (adj.homEquiv _ _).symm j.hom := by
    have := adj.leftAdjoint_preservesColimits
    rw [← (r S).inv_comp_eq]
    refine Cofan.IsColimit.hom_ext (isColimitCofanMkObjOfIsColimit P _ i hi) _ _ fun b => ?_
    have hr' : (r H).inv ≫ P.map (i b) ▷ P'.obj (𝟙_ D) = P.map (i b) ≫ (r S).inv := by
      rw [Iso.eq_comp_inv, Category.assoc, hr, Iso.inv_hom_id_assoc]
    have := (r H).inv ≫= ((h b).trans (he b).symm)
    simpa [Prod.mkHom, reassoc_of% hr'] using this
  refine (congrArg Function.Bijective (funext fun t => ?_)).mp
    ((j.homToEquiv.trans ((adj.homEquiv G _).symm.trans (r G).symm.homFromEquiv)).bijective)
  simpa [Prod.mkHom] using (key t).symm

end Monoidal

end SatakeTheory
