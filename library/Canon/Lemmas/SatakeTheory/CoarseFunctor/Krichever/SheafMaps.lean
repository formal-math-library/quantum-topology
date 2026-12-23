import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.PullbackMaps
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.TensorVectors

/-!
# Maps of sheaves from exterior powers

Let the categories of sheaves on some spaces be equivalent to monoidal ones, in which colours have
exterior products.  The maps from an exterior product of a colour to a sheaf `A` are the maps from a
power of the push-forward of the colour to an object `N`, if `A` and `N` come from one sheaf by
couniversal arrows.  Their values at vectors in the fibres at a point are the same.

## Main results

* `SatakeTheory.CoarseFunctor.exists_sheafEquiv`
-/

universe v₁ v₂ u₁ u₂

noncomputable section

namespace SatakeTheory.CoarseFunctor

open CategoryTheory MonoidalCategory CartesianMonoidalCategory BraidRep Functor.LaxMonoidal
  Functor.OplaxMonoidal Functor.Monoidal

variable {𝒮 : Type u₁} [Category.{v₁} 𝒮] {𝒜 : 𝒮 → Type u₂} [∀ A, Category.{v₂} (𝒜 A)]
  [∀ A, MonoidalCategory (𝒜 A)] [∀ A, SymmetricCategory (𝒜 A)] {F : TensorPullback 𝒜}
  {S : Type*} [Category* S] {G : S ⥤ 𝒮} {U E Z : S} {d : E ⟶ U}
  [CartesianMonoidalCategory S] [MonObj U] {D : Type*} [Category* D]
  {E' : D ⥤ 𝒜 (G.obj U)} [BraidedCategory S] [IsCommMonObj U] [E'.IsEquivalence]
  [HasConvolution (F.along G) U]

attribute [local instance] Hom.monoid Hom.commMonoid

/-- **Maps of sheaves from an exterior product** of a colour are the maps from a power of its
push-forward, with the same values at a point. -/
theorem exists_sheafEquiv {p : 𝟙_ S ⟶ E} (hp : p ≫ d = 1) {I : Type*} {l : List I}
    (hl : l.Nodup) {q : I → (Z ⟶ E)}
    (hq : ∀ T, Function.Bijective fun (f : T ⟶ Z) (j : {j // j ∈ l}) => f ≫ q j) {e : Z ⟶ U}
    (he : (l.map fun j => q j ≫ d).prod = e) {o : 𝟙_ S ⟶ Z} (ho : ∀ j, o ≫ q j = p)
    (he₁ : o ≫ e = 1) {T X Y B X₁ : 𝒮} {t : G.obj Z ⟶ Y} {s : Y ⟶ X} {b₀ : T ⟶ G.obj (𝟙_ S)}
    {z : T ⟶ Y} (hz : (b₀ ≫ G.map o) ≫ t = z) {y : T ⟶ X} (hy : z ≫ s = y) {m : I → (Y ⟶ B)}
    {m₀ : G.obj E ⟶ B} (hm : ∀ j, G.map (q j) ≫ m₀ = t ≫ m j) {c : I → (X ⟶ X₁)}
    {c₀ : G.obj E ⟶ X₁} (hc : ∀ j, G.map (q j) ≫ c₀ = t ≫ s ≫ c j) {O : 𝒜 B} {C : 𝒜 X₁}
    (h : HasPush (F.along G) d ((F.map m₀).obj O ⊗ (F.map c₀).obj C) E')
    {vT : T ⟶ B} (hv : b₀ ≫ G.map p ≫ m₀ = vT) (hv' : ∀ j, z ≫ m j = vT)
    {uT : T ⟶ X₁} (hu : b₀ ≫ G.map p ≫ c₀ = uT) (hu' : ∀ j, y ≫ c j = uT)
    {n : T ⟶ G.obj U} (hn : b₀ ≫ G.map 1 = n) (hn' : (b₀ ≫ G.map o) ≫ G.map e = n)
    -- sheaves
    {QX QY QT : Type*} [Category* QX] [Category* QY] [Category* QT] {tX : QX ⥤ 𝒜 X}
    [tX.IsEquivalence] {tY : QY ⥤ 𝒜 Y} [tY.IsEquivalence] {tT : QT ⥤ 𝒜 T} [tT.Full]
    [tT.Faithful] {s' : QX ⥤ QY} {z' : QY ⥤ QT} {y' : QX ⥤ QT} (ζ : s' ⋙ z' ≅ y')
    (ωs : s' ⋙ tY ≅ tX ⋙ F.map s) (ωz : z' ⋙ tT ≅ tY ⋙ F.map z) (ωy : y' ⋙ tT ≅ tX ⋙ F.map y)
    (hω : ∀ K, tT.map (ζ.hom.app K) ≫ ωy.hom.app K = ωz.hom.app (s'.obj K) ≫
      (F.map z).map (ωs.hom.app K) ≫ (F.comp hy).hom.app (tX.obj K)) {Φ : QX ⥤ QY}
    (θ : Φ ⋙ tY ≅ (s' ⋙ tY) ⋙
      tensorLeft ((exteriorProduct (fun j => F.map (m j)) l).obj fun _ => O))
    {K A : QX} (κ : tX.obj K ≅ (exteriorProduct (fun j => F.map (c j)) l).obj fun _ => C) {M : QY}
    {N : D} (a : Φ.obj A ⟶ M) (ha : ∀ B, Function.Bijective fun φ : B ⟶ A => Φ.map φ ≫ a)
    (b : (F.map t).obj (tY.obj M) ⟶ (F.map (G.map e)).obj (E'.obj N))
    (hb : ∀ B, Function.Bijective fun φ : B ⟶ tY.obj M => (F.map t).map φ ≫ b)
    {W Q : QT} (i : tT.obj W ≅ 𝟙_ _) (r : (F.map n).obj (E'.obj N) ⟶ tT.obj Q) {r' : z'.obj M ⟶ Q}
    (hr : tT.map r' = ωz.hom.app M ≫ mapAt F hz hn' b ≫ r) :
    letI := convolution (F.along G) E'
    ∃ β : (K ⟶ A) ≃ (tensorPow h.push l.length ⟶ N),
      ∀ φ (v : I → (𝟙_ (𝒜 (G.obj (𝟙_ S))) ⟶ (F.map (G.map p ≫ m₀)).obj O))
        (u : I → (𝟙_ (𝒜 (G.obj (𝟙_ S))) ⟶ (F.map (G.map p ≫ c₀)).obj C)),
        tT.preimage (i.hom ≫ exteriorVector (F.map y) (fun j => moveVector F hu (hu' j) (u j)) l ≫
            (F.map y).map κ.inv ≫ ωy.inv.app K) ≫ y'.map φ ≫
              (tensorVector ζ ωz θ (exteriorVector (F.map z)
                (fun j => moveVector F hv (hv' j) (v j)) l)).app A ≫ z'.map a ≫ r' =
          tT.preimage (i.hom ≫ ε (F.map b₀) ≫ (F.map b₀).map ((unitEquiv (F.along G) E' N).symm
            ((unitPow l.length fun j => h.coeff hp (vectorMul ((F.along G).map p)
              (v (l.get j) ≫ (F.comp rfl).inv.app O) (u (l.get j) ≫ (F.comp rfl).inv.app C))) ≫
                β φ)) ≫ (F.comp hn).hom.app (E'.obj N) ≫ r) := by
  let V := (exteriorProduct (fun j => F.map (m j)) l).obj fun _ => O
  have ha' (B : 𝒜 X) : Function.Bijective fun φ : B ⟶ tX.obj A =>
      V ◁ (F.map s).map φ ≫ V ◁ ωs.inv.app A ≫ θ.inv.app A ≫ tY.map a := by
    let i := tX.objObjPreimageIso B
    let j := V ◁ᵢ ((F.map s).mapIso i.symm ≪≫ ωs.symm.app _) ≪≫ θ.symm.app _
    refine (Function.Bijective.of_comp_iff _
      ((Functor.FullyFaithful.ofFullyFaithful tX).homEquiv.trans i.homFromEquiv).bijective).1 ?_
    convert (j.symm.homFromEquiv.bijective.comp
      ((Functor.FullyFaithful.ofFullyFaithful tY).map_bijective _ _)).comp (ha _) using 1
    funext φ
    have h₁ : (F.map s).map (tX.map φ) ≫ ωs.inv.app A = ωs.inv.app _ ≫ tY.map (s'.map φ) :=
      ωs.inv.naturality φ
    have h₂ : V ◁ tY.map (s'.map φ) ≫ θ.inv.app A = θ.inv.app _ ≫ tY.map (Φ.map φ) :=
      θ.inv.naturality φ
    change V ◁ (F.map s).map (i.inv ≫ tX.map φ) ≫ V ◁ ωs.inv.app A ≫ θ.inv.app A ≫ tY.map a =
      (V ◁ ((F.map s).map i.inv ≫ ωs.inv.app _) ≫ θ.inv.app _) ≫ tY.map (Φ.map φ ≫ a)
    rw [← whiskerLeft_comp_assoc, Functor.map_comp, Category.assoc, h₁]
    simp only [whiskerLeft_comp, Category.assoc, reassoc_of% h₂, tY.map_comp]
  obtain ⟨β, hβ⟩ := exists_pullbackEquiv F hp hl hq he ho he₁ hz hy hm hc h _ ha' b hb hv hv' hu hu'
    hn hn'
  refine ⟨((Functor.FullyFaithful.ofFullyFaithful tX).homEquiv.trans κ.homFromEquiv).trans β,
    fun φ v u => tT.map_injective ?_⟩
  have hω' : ωy.inv.app A ≫ tT.map (ζ.inv.app A) ≫ ωz.hom.app (s'.obj A) =
      (F.comp hy).inv.app (tX.obj A) ≫ (F.map z).map (ωs.inv.app A) := by
    have h₁ : (F.map z).map (ωs.hom.app A) ≫ (F.map z).map (ωs.inv.app A) = 𝟙 _ := by
      rw [← Functor.map_comp, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id]
    have h₂ : tT.map (ζ.hom.app A) ≫ tT.map (ζ.inv.app A) = 𝟙 _ := by
      rw [← Functor.map_comp, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id]
    refine (cancel_epi (tT.map (ζ.hom.app A) ≫ ωy.hom.app A)).1 ?_
    conv_rhs => rw [hω]
    simp only [Category.assoc, Iso.hom_inv_id_app_assoc, reassoc_of% h₂, h₁]
    exact (Category.comp_id _).symm
  have key (w : 𝟙_ _ ⟶ (F.map z).obj V) :
      ωy.inv.app A ≫ tT.map ((tensorVector ζ ωz θ w).app A ≫ z'.map a ≫ r') =
        (F.comp hy).inv.app (tX.obj A) ≫ coordAt w (μ (F.map z) _ _ ≫
          (F.map z).map (V ◁ ωs.inv.app A ≫ θ.inv.app A ≫ tY.map a) ≫ mapAt F hz hn' b) ≫ r := by
    have h₁ : (tensorValue ζ ωz θ).inv.app A = (F.map z).obj V ◁ (tT.map (ζ.inv.app A) ≫
        ωz.hom.app (s'.obj A)) ≫ μ (F.map z) V _ ≫ (F.map z).map (θ.inv.app A) ≫
          ωz.inv.app (Φ.obj A) := by
      simp [tensorValue, V]
    have h₂ : ωz.inv.app (Φ.obj A) ≫ tT.map (z'.map a) = (F.map z).map (tY.map a) ≫ ωz.inv.app M :=
      (ωz.inv.naturality a).symm
    have h₃ : (F.map z).obj V ◁ (F.map z).map (ωs.inv.app A) ≫ μ (F.map z) V _ =
        μ (F.map z) V _ ≫ (F.map z).map (V ◁ ωs.inv.app A) := μ_natural_right ..
    have h₄ : ωz.inv.app M ≫ tT.map r' = mapAt F hz hn' b ≫ r := by
      rw [hr]
      exact ωz.inv_hom_id_app_assoc M _
    rw [map_tensorVector_comp, h₁, comp_coordAt]
    simp only [Category.assoc]
    rw [← whiskerLeft_comp_assoc, hω', tT.map_comp, reassoc_of% h₂, h₄, whiskerLeft_comp_assoc,
      ← comp_coordAt, reassoc_of% h₃]
    simp [coordAt]
  have h₁ := hβ (κ.inv ≫ tX.map φ) v u
  have h₂ : ωy.inv.app K ≫ tT.map (y'.map φ) = (F.map y).map (tX.map φ) ≫ ωy.inv.app A :=
    (ωy.inv.naturality φ).symm
  rw [tT.map_comp, tT.map_preimage, tT.map_preimage, tT.map_comp]
  simp only [Category.assoc, reassoc_of% h₂]
  rw [key]
  refine Eq.trans ?_ (congrArg (i.hom ≫ ·) ((congrArg (· ≫ r) h₁.symm).trans
    ((Category.assoc _ _ _).trans (congrArg (ε _ ≫ ·) (Category.assoc _ _ _)))))
  simp only [Category.assoc, (F.map y).map_comp]
  rfl

end SatakeTheory.CoarseFunctor

end
