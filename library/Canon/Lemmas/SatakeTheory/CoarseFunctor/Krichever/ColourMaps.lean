import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.StageMaps

/-!
# Maps from exterior powers of colours are maps from tensor powers of their pushforwards

Let `E'` identify a category `D` with the objects over a commutative monoid `U`, with convolution,
and let `Z` classify the families of points of `E` with labels in a list `l` (bases of framed
points of a curve are such monoids). A colour `C` on a space `X` has the exterior power
`C ⊠ ⋯ ⊠ C` on the power of `X`. Maps from it to a sheaf `A` agree with the maps in `D` from a
tensor power of one object, the pushforward of `V ⊗ C`, to an object `N`, provided that `N` receives
a couniversal map from the tensor product of the exterior power of `V` with `A`.

Both kinds of maps have coefficients: along vectors of `V` and of `C` over one point a map from the
exterior power of `C` takes a value in the fibre of `A`, and a map from the tensor power takes a
value in the maps from the unit to `N`. The two agree.

## Main results

* `SatakeTheory.CoarseFunctor.exists_exteriorProduct_iso`: exterior products of isomorphic objects,
  with their vectors.
* `SatakeTheory.CoarseFunctor.map_exteriorVector`: monoidal functors keep exterior vectors.
* `SatakeTheory.CoarseFunctor.exists_colourEquiv`: maps from an exterior power are maps from a tensor
  power, with the same coefficients.
-/

universe v₁ v₂ u₁ u₂

noncomputable section

namespace SatakeTheory.CoarseFunctor

open CategoryTheory MonoidalCategory CartesianMonoidalCategory BraidRep Functor.LaxMonoidal
  Functor.OplaxMonoidal Functor.Monoidal

section

variable {I : Type*} {𝒜 ℬ : I → Type*} [∀ i, Category* (𝒜 i)] [∀ i, Category* (ℬ i)] {D E K : Type*}
  [Category* D] [MonoidalCategory D] [Category* E] [MonoidalCategory E] [Category* K]
  [MonoidalCategory K]

/-- Exterior products of isomorphic objects, with their vectors. -/
theorem exists_exteriorProduct_iso {F : ∀ i, 𝒜 i ⥤ D} {K : ∀ i, ℬ i ⥤ D} (G : D ⥤ E)
    [G.LaxMonoidal] {A : ∀ i, 𝒜 i} {B : ∀ i, ℬ i} (r : ∀ i, (F i).obj (A i) ≅ (K i).obj (B i))
    (l : List I) : ∃ θ : (exteriorProduct F l).obj A ≅ (exteriorProduct K l).obj B,
      ∀ a : ∀ i, 𝟙_ E ⟶ G.obj ((F i).obj (A i)),
        exteriorVector G a l ≫ G.map θ.hom =
          exteriorVector G (fun i => a i ≫ G.map (r i).hom) l := by
  induction l with
  | nil => exact ⟨Iso.refl _, fun a => (congrArg (_ ≫ ·) (G.map_id _)).trans (Category.comp_id _)⟩
  | cons i l ih =>
    obtain ⟨θ, hθ⟩ := ih
    exact ⟨r i ⊗ᵢ θ, fun a => (vectorMul_map _ _ _ _).trans (congrArg (vectorMul G _) (hθ a))⟩

/-- Monoidal functors keep products of vectors. -/
theorem map_vectorMul (G : D ⥤ E) [G.LaxMonoidal] (c : E ⥤ K) [c.Monoidal] {A B : D}
    (a : 𝟙_ E ⟶ G.obj A) (b : 𝟙_ E ⟶ G.obj B) : ε c ≫ c.map (vectorMul G a b) =
      vectorMul (G ⋙ c) (ε c ≫ c.map a) (ε c ≫ c.map b) := by
  have h := leftUnitor_inv_comp_map c a b (𝟙 _) (𝟙 _)
  rw [Category.comp_id, Category.comp_id, id_tensorHom_id, Category.comp_id] at h
  rw [vectorMul, vectorMul, reassoc_of% h]
  simp

/-- Monoidal functors keep products of vectors along a list. -/
theorem map_exteriorVector {F : ∀ i, 𝒜 i ⥤ D} (G : D ⥤ E) [G.LaxMonoidal] (c : E ⥤ K)
    [c.Monoidal] {C : ∀ i, 𝒜 i} (u : ∀ i, 𝟙_ E ⟶ G.obj ((F i).obj (C i))) (l : List I) :
    ε c ≫ c.map (exteriorVector G u l) =
      exteriorVector (G ⋙ c) (fun i => ε c ≫ c.map (u i)) l := by
  induction l with
  | nil => rfl
  | cons i l ih => exact (map_vectorMul G c _ _).trans (congrArg (vectorMul _ _) ih)

/-- Monoidal transformations keep products of vectors. -/
theorem vectorMul_app {G G' : D ⥤ E} [G.LaxMonoidal] [G'.LaxMonoidal] (τ : G ⟶ G')
    [NatTrans.IsMonoidal τ] {A B : D} (a : 𝟙_ E ⟶ G.obj A) (b : 𝟙_ E ⟶ G.obj B) :
    vectorMul G a b ≫ τ.app (A ⊗ B) = vectorMul G' (a ≫ τ.app A) (b ≫ τ.app B) := by
  rw [vectorMul, Category.assoc, Category.assoc, NatTrans.IsMonoidal.tensor,
    tensorHom_comp_tensorHom_assoc, vectorMul]

/-- The coordinate at a vector `a`, at a vector `b`, is the value at their product. -/
theorem comp_coordAt_mul {G : D ⥤ E} [G.LaxMonoidal] {A B : D} {N : E} (a : 𝟙_ E ⟶ G.obj A)
    (b : 𝟙_ E ⟶ G.obj B) (g : G.obj (A ⊗ B) ⟶ N) :
    b ≫ coordAt a (μ G A B ≫ g) = vectorMul G a b ≫ g := by
  rw [coordAt, vectorMul, leftUnitor_inv_naturality_assoc, ← tensorHom_def'_assoc, Category.assoc,
    Category.assoc]

end

variable {S : Type u₁} [Category.{v₁} S] {𝒜 : S → Type u₂} [∀ A, Category.{v₂} (𝒜 A)]
  [∀ A, MonoidalCategory (𝒜 A)] [∀ A, SymmetricCategory (𝒜 A)] {F : TensorPullback 𝒜}
  {U E Z : S} {d : E ⟶ U} [CartesianMonoidalCategory S] [MonObj U] {D : Type*} [Category* D]
  {E' : D ⥤ 𝒜 U} [BraidedCategory S] [IsCommMonObj U] [E'.IsEquivalence] [HasConvolution F U]

attribute [local instance] Hom.monoid Hom.commMonoid

variable {𝒳 𝒴 𝒬 ℬ 𝒳₁ : Type*} [Category* 𝒳] [MonoidalCategory 𝒳] [Category* 𝒴]
  [MonoidalCategory 𝒴] [Category* 𝒬] [MonoidalCategory 𝒬] [Category* ℬ] [Category* 𝒳₁]

/-- Maps from an exterior power of a colour `C` to `A` agree with maps from a tensor power of the
pushforward of `V ⊗ C` to `N`, for a couniversal map from `V ⊠ ⋯ ⊠ V ⊗ A` to `N`. The coefficients
of both along vectors of `V` and `C` over a point agree. -/
theorem exists_colourEquiv {p : 𝟙_ S ⟶ E} (hp : p ≫ d = 1) {I : Type*} {l : List I} (hl : l.Nodup)
    {q : I → (Z ⟶ E)}
    (hq : ∀ T, Function.Bijective fun (f : T ⟶ Z) (j : {j // j ∈ l}) => f ≫ q j) {e : Z ⟶ U}
    (he : (l.map fun j => q j ≫ d).prod = e) {o : 𝟙_ S ⟶ Z} (ho : ∀ j, o ≫ q j = p)
    (he₁ : o ≫ e = 1) (f : 𝒳 ⥤ 𝒴) [f.Monoidal] (g : 𝒴 ⥤ 𝒜 Z) [g.Monoidal]
    (c : 𝒜 (𝟙_ S) ⥤ 𝒬) [c.Monoidal] {w : 𝒴 ⥤ 𝒬} [w.Monoidal] (τ : g ⋙ F.map o ⋙ c ≅ w)
    [NatTrans.IsMonoidal τ.hom] {χ : I → (𝒳₁ ⥤ 𝒳)} {γ : I → (ℬ ⥤ 𝒴)} {O : ℬ} {C : 𝒳₁}
    {V C₁ : 𝒜 E} (r : ∀ j, (F.map (q j)).obj V ≅ g.obj ((γ j).obj O))
    (k : ∀ j, (F.map (q j)).obj C₁ ≅ g.obj (f.obj ((χ j).obj C))) (h : HasPush F d (V ⊗ C₁) E')
    {A : 𝒳} {M : 𝒴} {N : D} (a : (exteriorProduct γ l).obj (fun _ => O) ⊗ f.obj A ⟶ M)
    (ha : ∀ B, Function.Bijective fun φ : B ⟶ A => _ ◁ f.map φ ≫ a)
    (b : g.obj M ⟶ (F.map e).obj (E'.obj N))
    (hb : ∀ B, Function.Bijective fun φ : B ⟶ M => g.map φ ≫ b) :
    letI := convolution F E'
    ∃ β : ((exteriorProduct χ l).obj (fun _ => C) ⟶ A) ≃ (tensorPow h.push l.length ⟶ N),
      ∀ φ (v : I → (𝟙_ _ ⟶ (F.map p).obj V)) (u : I → (𝟙_ _ ⟶ (F.map p).obj C₁)),
        ε c ≫ c.map ((unitEquiv F E' N).symm
          ((unitPow l.length fun j =>
            h.coeff hp (vectorMul (F.map p) (v (l.get j)) (u (l.get j)))) ≫ β φ)) =
          exteriorVector (f ⋙ w) (fun j => (ε c ≫ c.map (u j ≫
            (F.comp (ho j)).inv.app C₁ ≫ (F.map o).map (k j).hom)) ≫ τ.hom.app _) l ≫
              w.map (f.map φ) ≫ coordAt (exteriorVector w (fun j => (ε c ≫ c.map (v j ≫
            (F.comp (ho j)).inv.app V ≫ (F.map o).map (r j).hom)) ≫ τ.hom.app _) l)
              (μ w _ _ ≫ w.map a ≫ τ.inv.app M ≫ c.map ((F.map o).map b ≫
                (F.comp he₁).hom.app (E'.obj N))) := by
  let := convolution F E'
  let G := F.map o
  obtain ⟨θ₁, hθ₁⟩ := exists_exteriorProduct_iso (F := fun j => F.map (q j))
    (K := fun j => γ j ⋙ g) (A := fun _ => V) (B := fun _ => O) G r l
  obtain ⟨θ₂, hθ₂⟩ := exists_exteriorProduct_comp_iso (F := γ) g G (fun _ => O) l
  let θ := θ₁ ≪≫ θ₂.symm
  let a' := θ.hom ▷ g.obj (f.obj A) ≫ μ g _ _ ≫ g.map a ≫ b
  have ha' (B) : Function.Bijective fun φ : B ⟶ A => _ ◁ (f ⋙ g).map φ ≫ a' := by
    let i := whiskerRightIso θ (g.obj (f.obj B)) ≪≫ μIso g _ _
    have h₁ : (fun φ : B ⟶ A => _ ◁ (f ⋙ g).map φ ≫ a') = i.symm.homFromEquiv ∘
        (fun φ => g.map φ ≫ b) ∘ fun φ => _ ◁ f.map φ ≫ a := by
      funext φ
      simp [i, a', Iso.homFromEquiv, whisker_exchange_assoc]
    rw [h₁]
    exact i.symm.homFromEquiv.bijective.comp ((hb _).comp (ha B))
  obtain ⟨β, hβ⟩ := exists_stageEquiv hp hl hq he ho he₁ (f ⋙ g) (fun j => (k j).symm) h a' ha'
  refine ⟨β, fun φ v u => ?_⟩
  rw [hβ, Equiv.symm_apply_apply]
  let y (j) := v j ≫ (F.comp (ho j)).inv.app V ≫ G.map (r j).hom
  let x (j) := u j ≫ (F.comp (ho j)).inv.app C₁ ≫ G.map (k j).hom
  have h₁ : exteriorVector G (fun j => v j ≫ (F.comp (ho j)).inv.app V) l ≫ G.map θ.hom =
      exteriorVector (g ⋙ G) y l := by
    have e₁ := hθ₁ fun j => v j ≫ (F.comp (ho j)).inv.app V
    simp only [Category.assoc] at e₁
    have e₂ := (hθ₂ y).symm
    rw [← e₁] at e₂
    refine (congrArg (_ ≫ ·) (G.map_comp _ _)).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) e₂).trans ((Category.assoc _ _ _).trans ?_)))
    exact (congrArg (_ ≫ ·) (Iso.map_hom_inv_id θ₂ G)).trans (Category.comp_id _)
  have h₂ (x') : vectorMul G (exteriorVector G (fun j => v j ≫ (F.comp (ho j)).inv.app V) l)
      x' ≫ G.map a' = vectorMul (g ⋙ G) (exteriorVector (g ⋙ G) y l) x' ≫
        (g ⋙ G).map a ≫ G.map b := by
    rw [← h₁]
    simp only [a', G.map_comp]
    rw [← Category.assoc, vectorMul_whiskerRight]
    simp [vectorMul]
  let σ : (g ⋙ G) ⋙ c ⟶ w := (Functor.associator g G c).hom ≫ τ.hom
  let σ' : ((f ⋙ g) ⋙ G) ⋙ c ⟶ f ⋙ w := (Functor.associator (f ⋙ g) G c).hom ≫
    (Functor.associator f g (G ⋙ c)).hom ≫ Functor.whiskerLeft f τ.hom
  have hσ (X) : σ.app X = τ.hom.app X := Category.id_comp _
  have hσ' (X) : σ'.app X = τ.hom.app (f.obj X) := (Category.id_comp _).trans (Category.id_comp _)
  have h₃ (A' B') (y' : 𝟙_ _ ⟶ (g ⋙ G).obj A') (x' : 𝟙_ _ ⟶ (g ⋙ G).obj B') :
      (ε c ≫ c.map (vectorMul (g ⋙ G) y' x')) ≫ τ.hom.app _ =
        vectorMul w ((ε c ≫ c.map y') ≫ τ.hom.app _) ((ε c ≫ c.map x') ≫ τ.hom.app _) := by
    rw [map_vectorMul, ← hσ, vectorMul_app, hσ, hσ]
  have h₄ : (ε c ≫ c.map (exteriorVector (g ⋙ G) y l)) ≫ τ.hom.app _ =
      exteriorVector w (fun j => (ε c ≫ c.map (y j)) ≫ τ.hom.app _) l := by
    rw [map_exteriorVector, ← hσ, exteriorVector_app]
    simp only [hσ]
  have h₅ : (ε c ≫ c.map (exteriorVector ((f ⋙ g) ⋙ G) x l ≫ (g ⋙ G).map (f.map φ))) ≫
      τ.hom.app _ = exteriorVector (f ⋙ w) (fun j => (ε c ≫ c.map (x j)) ≫ τ.hom.app _) l ≫
        w.map (f.map φ) := by
    have e₀ : (ε c ≫ c.map (exteriorVector ((f ⋙ g) ⋙ G) x l)) ≫ σ'.app _ =
        exteriorVector (f ⋙ w) (fun j => (ε c ≫ c.map (x j)) ≫ τ.hom.app _) l := by
      rw [map_exteriorVector, exteriorVector_app]
      simp only [hσ']
    have e₁ : (g ⋙ G ⋙ c).map (f.map φ) ≫ τ.hom.app _ = τ.hom.app _ ≫ w.map (f.map φ) :=
      τ.hom.naturality (f.map φ)
    rw [← e₀, hσ']
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg (_ ≫ ·) e₁)
    rw [c.map_comp]
    simp
  have h₆ : (g ⋙ G ⋙ c).map a = τ.hom.app _ ≫ w.map a ≫ τ.inv.app M := by
    rw [← τ.hom.naturality_assoc, Iso.hom_inv_id_app, Category.comp_id]
  refine Eq.trans ?_ ((comp_coordAt_mul (G := w) _ _ _).symm.trans (Category.assoc _ _ _))
  rw [← h₄, ← h₅, ← h₃]
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  have h₇ : τ.hom.app _ ≫ w.map a ≫ τ.inv.app M ≫ c.map (G.map b ≫
      (F.comp he₁).hom.app (E'.obj N)) = c.map ((g ⋙ G).map a ≫ G.map b ≫
        (F.comp he₁).hom.app (E'.obj N)) := by
    have := congrArg (· ≫ c.map (G.map b ≫ (F.comp he₁).hom.app (E'.obj N))) h₆
    simp only [Category.assoc] at this
    exact this.symm.trans (c.map_comp ((g ⋙ G).map a) _).symm
  refine Eq.trans ?_ (congrArg (_ ≫ ·) h₇.symm)
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine congrArg (ε c ≫ ·) (Eq.trans (congrArg c.map ?_) (c.map_comp _ _))
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (h₂ _)).trans ?_)
  simp only [Category.assoc]
  rfl

end SatakeTheory.CoarseFunctor

end
