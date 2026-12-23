import Canon.Lemmas.CategoryTheory.Monoidal.PushValues
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.PowerPush
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.PushColours

/-!
# Maps from exterior powers as maps from tensor powers

Let `D` have the convolution product of the sheaves over a commutative monoid object `U`, let `Z` be
a power of `E`, and let `B` be a sheaf on a space below `Z` with a couniversal arrow from `V ⊗ B` to
the pullback of an object `N` of `D`, for an exterior power `V` on `Z`.  Then maps from exterior
powers to `B` are maps in `D` from tensor powers to `N`, with the same values on vectors.

## Main results

* `SatakeTheory.CoarseFunctor.exists_stageEquiv`
-/

universe v₁ v₂ u₁ u₂

noncomputable section

namespace SatakeTheory.CoarseFunctor

open CategoryTheory MonoidalCategory CartesianMonoidalCategory BraidRep Functor.LaxMonoidal
  Functor.OplaxMonoidal Functor.Monoidal

variable {S : Type u₁} [Category.{v₁} S] {𝒜 : S → Type u₂} [∀ A, Category.{v₂} (𝒜 A)]
  [∀ A, MonoidalCategory (𝒜 A)] [∀ A, SymmetricCategory (𝒜 A)] {F : TensorPullback 𝒜}
  {U E Z : S} {d : E ⟶ U} [CartesianMonoidalCategory S] [MonObj U] {D : Type*} [Category* D]
  {E' : D ⥤ 𝒜 U} [BraidedCategory S] [IsCommMonObj U] [E'.IsEquivalence] [HasConvolution F U]

attribute [local instance] Hom.monoid Hom.commMonoid

/-- **Maps from exterior powers** to an object that represents maps to `N` are maps from tensor
powers, with the same values on vectors. -/
theorem exists_stageEquiv {p : 𝟙_ S ⟶ E} (hp : p ≫ d = 1) {I : Type*} {l : List I} (hl : l.Nodup)
    {q : I → (Z ⟶ E)}
    (hq : ∀ T, Function.Bijective fun (f : T ⟶ Z) (j : {j // j ∈ l}) => f ≫ q j) {e : Z ⟶ U}
    (he : (l.map fun j => q j ≫ d).prod = e) {o : 𝟙_ S ⟶ Z} (ho : ∀ j, o ≫ q j = p)
    (he₁ : o ≫ e = 1) {𝒵 𝒵₁ : Type*} [Category* 𝒵] [MonoidalCategory 𝒵] [Category* 𝒵₁]
    (P : 𝒵 ⥤ 𝒜 Z) [P.Monoidal] {ε : I → (𝒵₁ ⥤ 𝒵)} {V C₁ : 𝒜 E} {C : 𝒵₁}
    (k : ∀ j, P.obj ((ε j).obj C) ≅ (F.map (q j)).obj C₁) (h : HasPush F d (V ⊗ C₁) E')
    {B : 𝒵} {N : D} (a : (exteriorProduct (fun j => F.map (q j)) l).obj (fun _ => V) ⊗ P.obj B ⟶
      (F.map e).obj (E'.obj N))
    (ha : ∀ A, Function.Bijective fun φ : A ⟶ B => _ ◁ P.map φ ≫ a) :
    letI := convolution F E'
    ∃ b : ((exteriorProduct ε l).obj (fun _ => C) ⟶ B) ≃ (tensorPow h.push l.length ⟶ N),
      ∀ φ (v : I → (𝟙_ _ ⟶ (F.map p).obj V)) (u : I → (𝟙_ _ ⟶ (F.map p).obj C₁)),
        (unitPow l.length fun j => h.coeff hp (vectorMul (F.map p) (v (l.get j)) (u (l.get j)))) ≫
          b φ = unitEquiv F E' N (vectorMul (F.map o)
            (exteriorVector (F.map o) (fun j => v j ≫ (F.comp (ho j)).inv.app V) l)
            (exteriorVector (P ⋙ F.map o) (fun j => u j ≫ (F.comp (ho j)).inv.app C₁ ≫
              (F.map o).map (k j).inv) l ≫ (F.map o).map (P.map φ)) ≫ (F.map o).map a ≫
                (F.comp he₁).hom.app (E'.obj N)) := by
  let := convolution F E'
  let G := F.map o
  obtain ⟨h', i, hi⟩ := exists_tensorPow_iso h hp hl hq he ho he₁
  obtain ⟨θ₁, hθ₁⟩ := exists_exteriorProduct_comp_iso (F := ε) P G (fun _ => C) l
  let k' (j) : (F.map (q j)).obj V ⊗ (ε j ⋙ P).obj C ≅ (F.map (q j)).obj (V ⊗ C₁) :=
    (Iso.refl _ ⊗ᵢ k j) ≪≫ μIso (F.map (q j)) V C₁
  obtain ⟨θ₂, hθ₂⟩ := exists_exteriorProduct_tensor_iso (F := fun j => F.map (q j))
    (F' := fun j => ε j ⋙ P) (K := fun j => F.map (q j)) (A := fun _ => V) (B := fun _ => C)
    (Q := fun _ => V ⊗ C₁) G k' l
  let θ := whiskerLeftIso ((exteriorProduct (fun j => F.map (q j)) l).obj fun _ => V) θ₁ ≪≫ θ₂
  refine ⟨(Equiv.ofBijective _ (ha _)).trans (θ.homFromEquiv.trans
    ((h'.pushEquiv N).symm.trans i.homFromEquiv)), fun φ v u => ?_⟩
  let g := _ ◁ P.map φ ≫ a
  let f := (h'.pushEquiv N).symm (θ.inv ≫ g)
  have h₁ : vectorMul G (exteriorVector G (fun j => v j ≫ (F.comp (ho j)).inv.app V) l)
      (exteriorVector (P ⋙ G) (fun j => u j ≫ (F.comp (ho j)).inv.app C₁ ≫ G.map (k j).inv) l) ≫
        G.map θ.hom = exteriorVector G (fun j => vectorMul (F.map p) (v j) (u j) ≫
          (F.comp (ho j)).inv.app (V ⊗ C₁)) l := by
    refine (congrArg (_ ≫ ·) (G.map_comp _ _)).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) ((vectorMul_whiskerLeft _ _ _).trans
        (congrArg (vectorMul G _) (hθ₁ _)))).trans ((hθ₂ _ _).trans
          (exteriorVector_congr G fun j _ => ?_))))
    have h₂ := vectorMul_comp_app (F.comp (ho j)).inv (v j) (u j)
    have key {X Y Y' W : 𝒜 Z} (x : 𝟙_ _ ⟶ G.obj X) (y : 𝟙_ _ ⟶ G.obj Y') (i : Y ≅ Y')
        (g : X ⊗ Y' ⟶ W) : vectorMul G x (y ≫ G.map i.inv) ≫ G.map ((𝟙 X ⊗ₘ i.hom) ≫ g) =
          vectorMul G x y ≫ G.map g := by
      rw [G.map_comp, ← Category.assoc, vectorMul_map, G.map_id, Category.comp_id, Category.assoc,
        ← G.map_comp, Iso.inv_hom_id, G.map_id, Category.comp_id]
    refine (congrArg (fun y => vectorMul G _ y ≫ _) (Category.assoc _ _ _).symm).trans
      ((key _ _ (k j) _).trans ((congrArg (· ≫ _) h₂.symm).trans ?_))
    rw [Category.assoc, Category.assoc, ← G.map_comp, μIso_hom, δ_μ, G.map_id]
    exact congrArg (_ ≫ ·) (Category.comp_id _)
  have h₃ : (unitPow l.length fun j => h.coeff hp (vectorMul (F.map p) (v (l.get j))
      (u (l.get j)))) ≫ i.inv = h'.coeff he₁ (exteriorVector G (fun j =>
        vectorMul (F.map p) (v j) (u j) ≫ (F.comp (ho j)).inv.app (V ⊗ C₁)) l) := by
    rw [Iso.comp_inv_eq]
    exact (hi fun j => vectorMul (F.map p) (v j) (u j)).symm
  have h₄ := h'.coeff_comp he₁ (exteriorVector G (fun j =>
        vectorMul (F.map p) (v j) (u j) ≫ (F.comp (ho j)).inv.app (V ⊗ C₁)) l) f
  have h₅ : h'.pushEquiv N f = θ.inv ≫ g := Equiv.apply_symm_apply _ _
  rw [← h₃, h₅, ← h₁, Category.assoc, Category.assoc, ← G.map_comp_assoc, Iso.hom_inv_id_assoc,
    G.map_comp, Category.assoc] at h₄
  exact h₄.trans (congrArg (unitEquiv F E' N) ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) (vectorMul_whiskerLeft _ _ _))))

end SatakeTheory.CoarseFunctor

end
