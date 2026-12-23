import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.MovedVectors
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.PrestackMaps
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.PulledVectors

/-!
# Values at products of vectors of maps from exterior powers

The maps of quasi-coherent sheaves from an exterior power of a colour `O ⊗ C` are the maps from a
power of its push-forward.  Vectors of `O` over a space `V` and vectors of `C` at a point give
elements of the fibre of the colour, and so maps from the unit to the push-forward.  Here the values
of a map at products of the vectors are those of the corresponding map at these maps from the unit.

## Main results

* `SatakeTheory.CoarseFunctor.exteriorVector_moveVector`: products of vectors that are pulled back.
* `SatakeTheory.CoarseFunctor.exists_vectorEquiv`: the maps and their values.
-/

universe v₁ v₂ u₁ u₂ u

open CategoryTheory MonoidalCategory SSet DerivedGeometry DerivedGeometry.Prestack InfinityCat
  LanglandsSpectral.RankOne BraidRep CartesianMonoidalCategory InfinityCat.Operators

noncomputable section

namespace SatakeTheory.CoarseFunctor

section Vectors

variable {𝒮 : Type u₁} [Category.{v₁} 𝒮] {𝒜 : 𝒮 → Type u₂} [∀ A, Category.{v₂} (𝒜 A)]
  [∀ A, MonoidalCategory (𝒜 A)] [∀ A, SymmetricCategory (𝒜 A)] (F : TensorPullback 𝒜)
  {T A B P Y : 𝒮} {a : T ⟶ A} {m : A ⟶ B} {n : T ⟶ B} {z : T ⟶ Y} {c : A ⟶ P} {b : T ⟶ P}
  {q : P ⟶ B} {I : Type*} {l : List I} {t : I → (Y ⟶ B)} {O : 𝒜 B}

/-- Products of vectors that are pulled back and then moved to a point. -/
theorem exteriorVector_moveVector (hb : a ≫ c = b) (hm : c ≫ q = m) (hn : b ≫ q = n)
    (h : a ≫ m = n) (h' : ∀ j, z ≫ t j = n) (u : I → (𝟙_ (𝒜 P) ⟶ (F.map q).obj O)) :
    exteriorVector (F.map z) (fun j => moveVector F h (h' j)
      (mapVector (F.map c) (u j) ≫ (F.comp hm).hom.app O)) l =
        exteriorPowerVector F h' fun j => mapVector (F.map b) (u j) ≫ (F.comp hn).hom.app O :=
  congrArg (fun u => exteriorVector (F.map z) u l)
    (funext fun j => moveVector_mapVector F hb hm hn h (h' j) (u j))

/-- Products of vectors at a point that are pulled back and then moved to it. -/
theorem exteriorVector_moveVector_id {c : A ⟶ T} (hb : a ≫ c = 𝟙 T) (hm : c ≫ n = m)
    (h : a ≫ m = n) (h' : ∀ j, z ≫ t j = n) (u : I → (𝟙_ (𝒜 T) ⟶ (F.map n).obj O)) :
    exteriorVector (F.map z) (fun j => moveVector F h (h' j)
      (mapVector (F.map c) (u j) ≫ (F.comp hm).hom.app O)) l = exteriorPowerVector F h' u :=
  (exteriorVector_moveVector F hb hm (Category.id_comp n) h h' u).trans
    (congrArg (exteriorPowerVector F h') (funext fun j => mapVector_id F _ (u j)))

end Vectors

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)}

/-- Vectors along a square, by the comparisons of `colourPullbacks`. -/
theorem pullVector_eq_comp {P S B Q : Prestack k} {p : P ⟶ S} {q : Q ⟶ P} {b : Q ⟶ B} {r : B ⟶ S}
    (w : q ≫ p = b ≫ r) {s : ColoursQCoh hm S} (u : 𝟙_ _ ⟶ (pullbackColourMap hm p).obj s) :
    pullVector w u = (mapVector (pullbackColourMap hm q) u ≫
      ((colourPullbacks hm).comp w).hom.app s) ≫ ((colourPullbacks hm).comp rfl).inv.app s := by
  obtain ⟨e₁, h₁⟩ := isStrict_colourPullbacks hm w s
  obtain ⟨e₂, h₂⟩ := exists_inv_app_eq (isStrict_colourPullbacks hm (rfl : b ≫ r = b ≫ r) s)
  obtain ⟨e, he⟩ := exists_pullbackSquare_app (hm := hm) w s
  rw [pullVector_eq, squareVector, he, h₁, h₂]
  exact (congrArg (_ ≫ ·) (eqToHom_trans e₁ e₂).symm).trans (Category.assoc _ _ _).symm

attribute [local instance] Hom.monoid Hom.commMonoid

variable {S : Type*} [Category* S] {G : S ⥤ Prestack k}
  {U E Z : S} {d : E ⟶ U} [CartesianMonoidalCategory S] [BraidedCategory S] [MonObj U]
  [IsCommMonObj U] [HasConvolution ((colourPullbacks hm).along G) U]

/-- **Values at products of vectors** of maps of sheaves from an exterior power. -/
theorem exists_vectorEquiv {p : 𝟙_ S ⟶ E} (hp : p ≫ d = 1) {I : Type*} {l : List I} (hl : l.Nodup)
    {q : I → (Z ⟶ E)} (hq : ∀ T, Function.Bijective fun (f : T ⟶ Z) (j : {j // j ∈ l}) => f ≫ q j)
    {e : Z ⟶ U} (he : (l.map fun j => q j ≫ d).prod = e) {o : 𝟙_ S ⟶ Z} (ho : ∀ j, o ≫ q j = p)
    (he₁ : o ≫ e = 1) {X Y B X₁ : Prestack k} {t : G.obj Z ⟶ Y} {s : Y ⟶ X}
    {b₀ : point k ⟶ G.obj (𝟙_ S)} {z : point k ⟶ Y} (hz : (b₀ ≫ G.map o) ≫ t = z)
    {y : point k ⟶ X} (hy : z ≫ s = y) {m : I → (Y ⟶ B)} {m₀ : G.obj E ⟶ B}
    (hm₀ : ∀ j, G.map (q j) ≫ m₀ = t ≫ m j) {c : I → (X ⟶ X₁)} {c₀ : G.obj E ⟶ X₁}
    (hc₀ : ∀ j, G.map (q j) ≫ c₀ = t ≫ s ≫ c j) {O : ColoursQCoh hm B} {C : ColoursQCoh hm X₁}
    (h : HasPush ((colourPullbacks hm).along G) d
      ((pullbackColourMap hm m₀).obj O ⊗ (pullbackColourMap hm c₀).obj C) (toColours hm (G.obj U)))
    {V : Prestack k} {r₀ : G.obj (𝟙_ S) ⟶ V} {r₁ : V ⟶ B} (hr₁ : r₀ ≫ r₁ = G.map p ≫ m₀)
    {v₀ : point k ⟶ V} (hv₀ : b₀ ≫ r₀ = v₀) {vT : point k ⟶ B} (hv : v₀ ≫ r₁ = vT)
    (hv' : ∀ j, z ≫ m j = vT) {uT : point k ⟶ X₁} {c₁ : G.obj (𝟙_ S) ⟶ point k}
    (hc₁ : c₁ ≫ uT = G.map p ≫ c₀) (hb₀ : b₀ ≫ c₁ = 𝟙 _) (hu' : ∀ j, y ≫ c j = uT)
    {n : point k ⟶ G.obj U} (hn : b₀ ≫ G.map 1 = n) (hn' : (b₀ ≫ G.map o) ≫ G.map e = n)
    {Φ : StableHomotopy (isStableCategory_qcoh X) ⥤ StableHomotopy (isStableCategory_qcoh Y)}
    (θ : Φ ⋙ toColours hm Y ≅ (hoPull s ⋙ toColours hm Y) ⋙
      tensorLeft (exteriorPower (colourPullbacks hm) m O l))
    {K A : StableHomotopy (isStableCategory_qcoh X)}
    (κ : (toColours hm X).obj K ≅ exteriorPower (colourPullbacks hm) c C l)
    {M : StableHomotopy (isStableCategory_qcoh Y)}
    {N : StableHomotopy (isStableCategory_qcoh (G.obj U))} (a : Φ.obj A ⟶ M)
    (ha : ∀ B, Function.Bijective fun φ : B ⟶ A => Φ.map φ ≫ a)
    (b : (hoPull t).obj M ⟶ (hoPull (G.map e)).obj N)
    (hb : ∀ B, Function.Bijective fun φ : B ⟶ M => (hoPull t).map φ ≫ b)
    {r : (hoPull z).obj M ⟶ (hoPull n).obj N}
    (hr : Arrow.mk r = Arrow.mk ((hoPull (b₀ ≫ G.map o)).map b)) :
    letI := convolution ((colourPullbacks hm).along G) (toColours hm (G.obj U))
    ∃ β : (K ⟶ A) ≃ (tensorPow h.push l.length ⟶ N),
      ∀ φ (v : I → (𝟙_ _ ⟶ (pullbackColourMap hm r₁).obj O))
        (u : I → (𝟙_ _ ⟶ (pullbackColourMap hm uT).obj C)),
        pointVector hm κ (exteriorPowerVector (colourPullbacks hm) hu' u) ≫ (hoPull y).map φ ≫
          (tensorVector (hoPullComp hy) (toColoursPull hm z) θ
            (exteriorPowerVector (colourPullbacks hm) hv' fun j =>
              mapVector (pullbackColourMap hm v₀) (v j) ≫
                ((colourPullbacks hm).comp hv).hom.app O)).app A ≫ (hoPull z).map a ≫ r =
          unitMapValue hn (nonempty_toColours_unitObject_iso hm (point k)).some
            ((toColoursPull hm n).inv.app N) ((unitPow l.length fun j => h.coeff hp
              (vectorMul (((colourPullbacks hm).along G).map p) (pullVector hr₁ (v (l.get j)))
                (pullVector hc₁ (u (l.get j))))) ≫ β φ) := by
  have hv₁ : b₀ ≫ G.map p ≫ m₀ = vT := by rw [← hr₁, ← Category.assoc, hv₀, hv]
  have hu₁ : b₀ ≫ G.map p ≫ c₀ = uT := by rw [← hc₁, ← Category.assoc, hb₀, Category.id_comp]
  obtain ⟨β, hβ⟩ := exists_prestackEquiv hp hl hq he ho he₁ hz hy hm₀ hc₀ h hv₁ hv' hu₁ hu' hn hn' θ
    κ a ha b hb hr
  refine ⟨β, fun φ v u => ?_⟩
  have h₁ := exteriorVector_moveVector (l := l) (colourPullbacks hm) hv₀ hr₁ hv hv₁ hv' v
  have h₂ := exteriorVector_moveVector_id (l := l) (colourPullbacks hm) hb₀ hc₁ hu₁ hu' u
  simp only [pullVector_eq_comp]
  refine Eq.trans ?_ (hβ φ (fun j => mapVector (pullbackColourMap hm r₀) (v j) ≫
    ((colourPullbacks hm).comp hr₁).hom.app O) fun j => mapVector (pullbackColourMap hm c₁) (u j) ≫
      ((colourPullbacks hm).comp hc₁).hom.app C)
  exact congrArg₂ (fun x y' => pointVector hm κ x ≫ (hoPull y).map φ ≫
    (tensorVector (hoPullComp hy) (toColoursPull hm z) θ y').app A ≫ (hoPull z).map a ≫ r)
      h₂.symm h₁.symm

end SatakeTheory.CoarseFunctor

end
