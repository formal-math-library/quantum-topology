import Canon.Lemmas.CategoryTheory.Monoidal.StrictPullback
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.ColourMaps

/-!
# Maps from exterior powers of pulled back colours

Maps from an exterior power of a colour agree with maps from a tensor power of its pushforward. Here
this is stated for functors that are pullbacks along maps of spaces. The coefficients of such maps
are then their values at one point, along vectors moved to this point.

## Main definitions

* `SatakeTheory.CoarseFunctor.moveVector`: a vector at a point over another one.
* `SatakeTheory.CoarseFunctor.mapAt`: the value of a map of pullbacks at a point.

## Main results

* `SatakeTheory.CoarseFunctor.exists_pullbackEquiv`: maps from exterior powers of pulled back colours.
-/

universe v₁ v₂ u₁ u₂

noncomputable section

namespace SatakeTheory.CoarseFunctor

open CategoryTheory MonoidalCategory CartesianMonoidalCategory BraidRep Functor.LaxMonoidal
  Functor.OplaxMonoidal Functor.Monoidal

variable {𝒮 : Type u₁} [Category.{v₁} 𝒮] {𝒜 : 𝒮 → Type u₂} [∀ A, Category.{v₂} (𝒜 A)]
  [∀ A, MonoidalCategory (𝒜 A)] [∀ A, SymmetricCategory (𝒜 A)] (F : TensorPullback 𝒜)

section Vectors

variable {T A B Y : 𝒮} {a : T ⟶ A} {m : A ⟶ B} {n : T ⟶ B} {y : T ⟶ Y} {t : Y ⟶ B} {O : 𝒜 B}

/-- The vector of an object over `B` at a point of `A` over a point of `B`. -/
def moveVector (h : a ≫ m = n) (h' : y ≫ t = n) (u : 𝟙_ (𝒜 A) ⟶ (F.map m).obj O) :
    𝟙_ (𝒜 T) ⟶ (F.map y).obj ((F.map t).obj O) :=
  ε (F.map a) ≫ (F.map a).map u ≫ (F.comp h).hom.app O ≫ (F.comp h').inv.app O

variable {M : 𝒜 B} {N : 𝒜 Y} {e : A ⟶ Y}

/-- The value of a map of pullbacks at a point. -/
def mapAt (h : a ≫ m = n) (h' : a ≫ e = y) (b : (F.map m).obj M ⟶ (F.map e).obj N) :
    (F.map n).obj M ⟶ (F.map y).obj N :=
  (F.comp h).inv.app M ≫ (F.map a).map b ≫ (F.comp h').hom.app N

variable {E Z : 𝒮}

/-- Moving a vector through the spaces in between does not change it. -/
theorem moveVector_eq {b₀ : T ⟶ A} {o : A ⟶ Z} {q : Z ⟶ E} {p : A ⟶ E} (hp : o ≫ q = p)
    {m₀ : E ⟶ B} {t : Z ⟶ Y} {m : Y ⟶ B} (hm : q ≫ m₀ = t ≫ m) {z : T ⟶ Y}
    (hz : (b₀ ≫ o) ≫ t = z) (hv : b₀ ≫ p ≫ m₀ = n) (hv' : z ≫ m = n)
    (v : 𝟙_ (𝒜 A) ⟶ (F.map (p ≫ m₀)).obj O) :
    (ε (F.map b₀) ≫ (F.map b₀).map ((v ≫ (F.comp rfl).inv.app O) ≫
      (F.comp hp).inv.app ((F.map m₀).obj O) ≫ (F.map o).map ((F.comp hm).hom.app O ≫
        (F.comp rfl).inv.app O))) ≫ (F.comp rfl).hom.app ((F.map t).obj ((F.map m).obj O)) ≫
          (F.comp hz).hom.app ((F.map m).obj O) = moveVector F hv hv' v := by
  have h₂ : o ≫ t ≫ m = p ≫ m₀ := by rw [← hm, reassoc_of% hp]
  have h₃ : (b₀ ≫ o) ≫ t ≫ m = n := by rw [Category.assoc, h₂, hv]
  have k₁ := F.comp_assoc hz rfl h₃ hv' O
  have k₃ := F.comp_assoc rfl h₂ hv h₃ O
  have k₄ := F.comp_assoc hp hm h₂ rfl O
  rw [← cancel_mono ((F.comp hv').hom.app O), moveVector]
  have n₁ := (F.comp (rfl : b₀ ≫ o = _)).hom.naturality ((F.comp (rfl : t ≫ m = _)).hom.app O)
  simp only [Functor.comp_map] at n₁
  simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id, ← k₁, Functor.map_comp]
  have key : (F.comp (rfl : p ≫ m₀ = _)).inv.app O ≫ (F.comp hp).inv.app ((F.map m₀).obj O) ≫
      (F.map o).map ((F.comp hm).hom.app O) ≫ (F.map o).map ((F.comp (rfl : t ≫ m = _)).inv.app O) ≫
        (F.map o).map ((F.comp (rfl : t ≫ m = _)).hom.app O) ≫ (F.comp h₂).hom.app O = 𝟙 _ := by
    rw [← Functor.map_comp_assoc (F.map o) ((F.comp (rfl : t ≫ m = _)).inv.app O),
      Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp, k₄,
      Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app]
  have key' := congrArg (F.map b₀).map key
  simp only [Functor.map_comp, CategoryTheory.Functor.map_id] at key'
  erw [← reassoc_of% n₁, ← k₃, reassoc_of% key']

/-- Pullbacks along four maps, in two ways. -/
theorem comp_hom_app_eq {X : 𝒮} {b₀ : T ⟶ A} {o : A ⟶ Z} {t : Z ⟶ Y} {s : Y ⟶ X} {z : T ⟶ Y}
    {y : T ⟶ X} (hz : (b₀ ≫ o) ≫ t = z) (hy : z ≫ s = y) (h : (b₀ ≫ o) ≫ t ≫ s = y) (W : 𝒜 X) :
    (F.map b₀).map ((F.map o).map ((F.comp rfl).inv.app W)) ≫
      (F.comp rfl).hom.app ((F.map t).obj ((F.map s).obj W)) ≫
        (F.comp hz).hom.app ((F.map s).obj W) ≫ (F.comp hy).hom.app W =
      (F.comp rfl).hom.app ((F.map (t ≫ s)).obj W) ≫ (F.comp h).hom.app W := by
  have k := F.comp_assoc hz rfl h hy W
  have n₁ := (F.comp (rfl : b₀ ≫ o = _)).hom.naturality ((F.comp (rfl : t ≫ s = _)).inv.app W)
  simp only [Functor.comp_map] at n₁
  rw [← k]
  erw [reassoc_of% n₁]
  rw [← Functor.map_comp_assoc, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id,
    Category.id_comp]

/-- Moving a vector through the spaces in between, over two maps, does not change it. -/
theorem moveVector_comp_eq {X : 𝒮} {b₀ : T ⟶ A} {o : A ⟶ Z} {q : Z ⟶ E} {p : A ⟶ E} (hp : o ≫ q = p)
    {m₀ : E ⟶ B} {t : Z ⟶ Y} {s : Y ⟶ X} {m : X ⟶ B} (hm : q ≫ m₀ = (t ≫ s) ≫ m) {z : T ⟶ Y}
    {y : T ⟶ X} (hz : (b₀ ≫ o) ≫ t = z) (hy : z ≫ s = y) (hv : b₀ ≫ p ≫ m₀ = n) (hv' : y ≫ m = n)
    (v : 𝟙_ (𝒜 A) ⟶ (F.map (p ≫ m₀)).obj O) :
    ((ε (F.map b₀) ≫ (F.map b₀).map ((v ≫ (F.comp rfl).inv.app O) ≫
      (F.comp hp).inv.app ((F.map m₀).obj O) ≫ (F.map o).map ((F.comp hm).hom.app O ≫
        (F.comp rfl).inv.app O ≫ (F.comp rfl).inv.app ((F.map m).obj O)))) ≫
          (F.comp rfl).hom.app ((F.map t).obj ((F.map s).obj ((F.map m).obj O))) ≫
            (F.comp hz).hom.app ((F.map s).obj ((F.map m).obj O))) ≫
              (F.comp hy).hom.app ((F.map m).obj O) = moveVector F hv hv' v := by
  have h : (b₀ ≫ o) ≫ t ≫ s = y := by rw [← Category.assoc, hz, hy]
  rw [← moveVector_eq F hp hm h hv hv' v, ← comp_hom_app_eq F hz hy h]
  simp only [Functor.map_comp, Category.assoc]

/-- The value of a map of pullbacks at a point, through the spaces in between. -/
theorem mapAt_eq {Y' : 𝒮} {M : 𝒜 Y} {N : 𝒜 Y'} {b₀ : T ⟶ A} {o : A ⟶ Z} {t : Z ⟶ Y} {z : T ⟶ Y}
    (hz : (b₀ ≫ o) ≫ t = z) {e : Z ⟶ Y'} {i : A ⟶ Y'} {n : T ⟶ Y'} (he : o ≫ e = i)
    (hn : b₀ ≫ i = n) (hn' : (b₀ ≫ o) ≫ e = n) (b : (F.map t).obj M ⟶ (F.map e).obj N) :
    ((F.comp hz).inv.app M ≫ (F.comp rfl).inv.app ((F.map t).obj M)) ≫
      (F.map b₀).map ((F.map o).map b ≫ (F.comp he).hom.app N) ≫ (F.comp hn).hom.app N =
        mapAt F hz hn' b := by
  have k := F.comp_assoc rfl he hn hn' N
  have n₁ := (F.comp (rfl : b₀ ≫ o = _)).inv.naturality b
  simp only [Functor.comp_map] at n₁
  rw [mapAt, Functor.map_comp, Category.assoc, Category.assoc, k]
  erw [← reassoc_of% n₁, Iso.inv_hom_id_app_assoc]

end Vectors

variable {S : Type*} [Category* S] {G : S ⥤ 𝒮} {U E Z : S} {d : E ⟶ U}
  [CartesianMonoidalCategory S] [MonObj U] {D : Type*} [Category* D]
  {E' : D ⥤ 𝒜 (G.obj U)} [BraidedCategory S] [IsCommMonObj U] [E'.IsEquivalence]
  [HasConvolution (F.along G) U]

attribute [local instance] Hom.monoid Hom.commMonoid

/-- Maps from an exterior power of a pulled back colour agree with maps from a tensor power of its
pushforward. Their coefficients are values at one point, along vectors moved to this point. -/
theorem exists_pullbackEquiv {p : 𝟙_ S ⟶ E} (hp : p ≫ d = 1) {I : Type*} {l : List I}
    (hl : l.Nodup) {q : I → (Z ⟶ E)}
    (hq : ∀ T, Function.Bijective fun (f : T ⟶ Z) (j : {j // j ∈ l}) => f ≫ q j) {e : Z ⟶ U}
    (he : (l.map fun j => q j ≫ d).prod = e) {o : 𝟙_ S ⟶ Z} (ho : ∀ j, o ≫ q j = p)
    (he₁ : o ≫ e = 1) {T X Y B X₁ : 𝒮} {t : G.obj Z ⟶ Y} {s : Y ⟶ X} {b₀ : T ⟶ G.obj (𝟙_ S)}
    {z : T ⟶ Y} (hz : (b₀ ≫ G.map o) ≫ t = z) {y : T ⟶ X} (hy : z ≫ s = y) {m : I → (Y ⟶ B)}
    {m₀ : G.obj E ⟶ B} (hm : ∀ j, G.map (q j) ≫ m₀ = t ≫ m j) {c : I → (X ⟶ X₁)}
    {c₀ : G.obj E ⟶ X₁} (hc : ∀ j, G.map (q j) ≫ c₀ = t ≫ s ≫ c j) {O : 𝒜 B} {C : 𝒜 X₁}
    (h : HasPush (F.along G) d ((F.map m₀).obj O ⊗ (F.map c₀).obj C) E') {A : 𝒜 X} {M : 𝒜 Y} {N : D}
    (a : (exteriorProduct (fun j => F.map (m j)) l).obj (fun _ => O) ⊗ (F.map s).obj A ⟶ M)
    (ha : ∀ B, Function.Bijective fun φ : B ⟶ A => _ ◁ (F.map s).map φ ≫ a)
    (b : (F.map t).obj M ⟶ (F.map (G.map e)).obj (E'.obj N))
    (hb : ∀ B, Function.Bijective fun φ : B ⟶ M => (F.map t).map φ ≫ b)
    {vT : T ⟶ B} (hv : b₀ ≫ G.map p ≫ m₀ = vT) (hv' : ∀ j, z ≫ m j = vT)
    {uT : T ⟶ X₁} (hu : b₀ ≫ G.map p ≫ c₀ = uT) (hu' : ∀ j, y ≫ c j = uT)
    {n : T ⟶ G.obj U} (hn : b₀ ≫ G.map 1 = n) (hn' : (b₀ ≫ G.map o) ≫ G.map e = n) :
    letI := convolution (F.along G) E'
    ∃ β : ((exteriorProduct (fun j => F.map (c j)) l).obj (fun _ => C) ⟶ A) ≃
        (tensorPow h.push l.length ⟶ N),
      ∀ φ (v : I → (𝟙_ (𝒜 (G.obj (𝟙_ S))) ⟶ (F.map (G.map p ≫ m₀)).obj O))
        (u : I → (𝟙_ (𝒜 (G.obj (𝟙_ S))) ⟶ (F.map (G.map p ≫ c₀)).obj C)),
        ε (F.map b₀) ≫ (F.map b₀).map ((unitEquiv (F.along G) E' N).symm
          ((unitPow l.length fun j => h.coeff hp (vectorMul ((F.along G).map p)
            (v (l.get j) ≫ (F.comp rfl).inv.app O) (u (l.get j) ≫ (F.comp rfl).inv.app C))) ≫
              β φ)) ≫ (F.comp hn).hom.app (E'.obj N) =
          exteriorVector (F.map y) (fun j => moveVector F hu (hu' j) (u j)) l ≫
            (F.map y).map φ ≫ (F.comp hy).inv.app A ≫
              coordAt (exteriorVector (F.map z) (fun j => moveVector F hv (hv' j) (v j)) l)
                (μ (F.map z) _ _ ≫ (F.map z).map a ≫ mapAt F hz hn' b) := by
  let := convolution (F.along G) E'
  let τ : F.map t ⋙ (F.along G).map o ⋙ F.map b₀ ≅ F.map z :=
    Functor.isoWhiskerLeft (F.map t) (F.comp (rfl : b₀ ≫ G.map o = _)) ≪≫ F.comp hz
  have : NatTrans.IsMonoidal τ.hom :=
    inferInstanceAs (NatTrans.IsMonoidal (Functor.whiskerLeft (F.map t)
      (F.comp (rfl : b₀ ≫ G.map o = _)).hom ≫ (F.comp hz).hom))
  have hc' (j) : G.map (q j) ≫ c₀ = (t ≫ s) ≫ c j := (hc j).trans (Category.assoc _ _ _).symm
  obtain ⟨β, hβ⟩ := exists_colourEquiv (F := F.along G) hp hl hq he ho he₁ (F.map s) (F.map t)
    (F.map b₀) τ (γ := fun j => F.map (m j)) (χ := fun j => F.map (c j)) (O := O) (C := C)
    (fun j => (F.comp (hm j)).app O ≪≫ ((F.comp rfl).app O).symm)
    (fun j => (F.comp (hc' j)).app C ≪≫ ((F.comp rfl).app C).symm ≪≫
      ((F.comp rfl).app ((F.map (c j)).obj C)).symm) h a ha b hb
  refine ⟨β, fun φ v u => ?_⟩
  have h₁ := hβ φ (fun j => v j ≫ (F.comp rfl).inv.app O) (fun j => u j ≫ (F.comp rfl).inv.app C)
  have key (U') (V') (hU : ∀ j, U' j ≫ (F.comp hy).hom.app _ = moveVector F hu (hu' j) (u j))
      (hV : ∀ j, V' j = moveVector F hv (hv' j) (v j)) (b')
      (hb : b' ≫ (F.comp hn).hom.app (E'.obj N) = mapAt F hz hn' b) :
      (exteriorVector (F.map s ⋙ F.map z) U' l ≫ (F.map z).map ((F.map s).map φ) ≫
        coordAt (exteriorVector (F.map z) V' l) (μ (F.map z) _ _ ≫ (F.map z).map a ≫ b')) ≫
          (F.comp hn).hom.app (E'.obj N) =
        exteriorVector (F.map y) (fun j => moveVector F hu (hu' j) (u j)) l ≫
          (F.map y).map φ ≫ (F.comp hy).inv.app A ≫
            coordAt (exteriorVector (F.map z) (fun j => moveVector F hv (hv' j) (v j)) l)
              (μ (F.map z) _ _ ≫ (F.map z).map a ≫ mapAt F hz hn' b) := by
    obtain rfl : V' = fun j => moveVector F hv (hv' j) (v j) := funext hV
    have k₁ : exteriorVector (F.map y) (fun j => moveVector F hu (hu' j) (u j)) l =
        exteriorVector (F.map s ⋙ F.map z) U' l ≫ (F.comp hy).hom.app _ := by
      rw [exteriorVector_app]
      exact congrArg (exteriorVector (F.map y) · l) (funext fun j => (hU j).symm)
    have k₂ := (F.comp hy).hom.naturality φ
    rw [k₁, ← hb]
    simp only [Category.assoc, coordAt]
    erw [← reassoc_of% k₂, Iso.hom_inv_id_app_assoc]
    rfl
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans (key _ _ (fun j => ?_)
    (fun j => ?_) _ ?_))
  · exact moveVector_comp_eq F ((G.map_comp _ _).symm.trans (congrArg G.map (ho j))) (hc' j) hz hy
      hu (hu' j) (u j)
  · exact moveVector_eq F ((G.map_comp _ _).symm.trans (congrArg G.map (ho j))) (hm j) hz hv (hv' j)
      (v j)
  · exact (Category.assoc _ _ _).trans
      (mapAt_eq F hz ((G.map_comp _ _).symm.trans (congrArg G.map he₁)) hn hn' b)

end SatakeTheory.CoarseFunctor

end
