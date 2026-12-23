import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.KeptCouniversal
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.ConvolutionValues
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.ChartCoefficients
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.OperatorPowers
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.SheafMaps

/-!
# Maps of quasi-coherent sheaves from exterior powers

The maps of quasi-coherent sheaves on a prestack from an exterior power of a colour are the maps
from a power of its push-forward, with the same values at a point.  Pullbacks of sheaves and of
colours, along a map or along two maps, differ by identifications of objects, so that they do not
change the arrow between the values at the point.

## Main results

* `SatakeTheory.CoarseFunctor.exists_hoPullComp_app`,
  `SatakeTheory.CoarseFunctor.exists_toColoursPull_app`: the identifications.
* `SatakeTheory.CoarseFunctor.exists_prestackEquiv`: the maps of sheaves.
-/

universe u

open CategoryTheory MonoidalCategory SSet DerivedGeometry DerivedGeometry.Prestack InfinityCat
  LanglandsSpectral.RankOne BraidRep CartesianMonoidalCategory InfinityCat.Operators

noncomputable section

namespace SatakeTheory.CoarseFunctor

section Identifications

variable {A B C A' B' C' : Type*} [Category* A] [Category* B] [Category* C] [Category* A']
  [Category* B'] [Category* C']

/-- The inverse of an identification of objects is one. -/
theorem exists_inv_app_eq {F G : A ⥤ B} {i : F ≅ G} {K : A} (h : ∃ e, i.hom.app K = eqToHom e) :
    ∃ e, i.inv.app K = eqToHom e := by
  obtain ⟨e, h⟩ := h
  refine ⟨e.symm, ?_⟩
  rw [← cancel_epi (i.hom.app K), Iso.hom_inv_id_app, h]
  exact (eqToHom_trans e e.symm).symm

/-- Identifications of the ends of an arrow do not change it. -/
theorem arrowMk_comp_eq {W X Y Z : A} {f : W ⟶ X} (g : X ⟶ Y) {h : Y ⟶ Z} (hf : ∃ e, f = eqToHom e)
    (hh : ∃ e, h = eqToHom e) : Arrow.mk (f ≫ g ≫ h) = Arrow.mk g := by
  obtain ⟨rfl, rfl⟩ := hf
  obtain ⟨rfl, rfl⟩ := hh
  simp

theorem arrowMk_map_eq_map {F G : A ⥤ B} (i : F ≅ G) (h : ∀ K, ∃ e, i.hom.app K = eqToHom e)
    {X Y : A} (f : X ⟶ Y) : Arrow.mk (F.map f) = Arrow.mk (G.map f) :=
  (congrArg Arrow.mk (NatIso.naturality_2 i f)).symm.trans
    (arrowMk_comp_eq _ (h X) (exists_inv_app_eq (h Y)))

theorem arrowMk_mapAt {S : Type*} [Category* S] {𝒜 : S → Type*} [∀ A, Category* (𝒜 A)]
    [∀ A, MonoidalCategory (𝒜 A)] [∀ A, SymmetricCategory (𝒜 A)] {F : TensorPullback 𝒜}
    (hF : F.IsStrict) {T A B Y : S} {a : T ⟶ A} {m : A ⟶ B} {n : T ⟶ B} {y : T ⟶ Y} {M : 𝒜 B}
    {N : 𝒜 Y} {e : A ⟶ Y} (h : a ≫ m = n) (h' : a ≫ e = y)
    (b : (F.map m).obj M ⟶ (F.map e).obj N) :
    Arrow.mk (mapAt F h h' b) = Arrow.mk ((F.map a).map b) :=
  arrowMk_comp_eq _ (exists_inv_app_eq (hF h M)) (hF h' N)

variable {G : A ⥤ B} {F : B ⥤ C} {H : A ⥤ C} {G' : A' ⥤ B'} {F' : B' ⥤ C'}
  {H' : A' ⥤ C'} {a : A ⥤ A'} {b : B ⥤ B'} {c : C ⥤ C'} (α : G ⋙ F ≅ H) (α' : G' ⋙ F' ≅ H')
  (β : G ⋙ b ≅ a ⋙ G') (γ : F ⋙ c ≅ b ⋙ F') (δ : H ⋙ c ≅ a ⋙ H')

/-- Identifications of objects are compatible. -/
theorem app_comp_of_eqToHom (K : A) (hα : ∃ e, α.hom.app K = eqToHom e)
    (hα' : ∃ e, α'.hom.app (a.obj K) = eqToHom e) (hβ : ∃ e, β.hom.app K = eqToHom e)
    (hγ : ∃ e, γ.hom.app (G.obj K) = eqToHom e) (hδ : ∃ e, δ.hom.app K = eqToHom e) :
    c.map (α.hom.app K) ≫ δ.hom.app K =
      γ.hom.app (G.obj K) ≫ F'.map (β.hom.app K) ≫ α'.hom.app (a.obj K) := by
  obtain ⟨e₁, h₁⟩ := hα
  obtain ⟨e₂, h₂⟩ := hα'
  obtain ⟨e₃, h₃⟩ := hβ
  obtain ⟨e₄, h₄⟩ := hγ
  obtain ⟨e₅, h₅⟩ := hδ
  rw [h₁, h₂, h₃, h₄, h₅, eqToHom_map, eqToHom_map]
  refine (eqToHom_trans _ _).trans (Eq.symm ?_)
  exact (congrArg (_ ≫ ·) (eqToHom_trans _ _)).trans (eqToHom_trans _ _)

end Identifications

theorem exists_underlyingToColoursIso_app {C D : SymmetricMonoidalInfinityCategory.{u}}
    {f : C.total ⟶ D.total} (hf : C.IsSymmetricMonoidalFunctor D f) (x) :
    ∃ e, (underlyingToColoursIso hf).hom.app x = eqToHom e :=
  ⟨rfl, rfl⟩

section

variable {k : Type u} [Field k] [CharZero k] {S T V : Prestack k} {f : S ⟶ T} {g : T ⟶ V}
  {h : S ⟶ V} (w : f ≫ g = h)

include w in
theorem hoPull_comp : hoPull g ⋙ hoPull f = hoPull h := by
  subst w
  exact ((congrArg (StableHomotopy.map _ _) (underlyingPullback_comp f g)).trans
    (StableHomotopy.map_comp _ _)).symm

theorem hoPullComp_hom : (hoPullComp w).hom = eqToHom (hoPull_comp w) :=
  rfl

/-- Pullback along a composite is an identification of objects. -/
theorem exists_hoPullComp_app (K) : ∃ e, (hoPullComp w).hom.app K = eqToHom e :=
  ⟨_, (congrArg (fun τ : hoPull g ⋙ hoPull f ⟶ hoPull h => τ.app K) (hoPullComp_hom w)).trans
    (eqToHom_app (hoPull_comp w) K)⟩

variable [Quasicategory (DGAlgebra k)] (hm : IsCoCartesianFamily (moduleFamilyProj k))

/-- The comparison of pullbacks is an identification of objects. -/
theorem exists_toColoursPull_app (f : S ⟶ T) (K) :
    ∃ e, (toColoursPull hm f).hom.app K = eqToHom e :=
  exists_inv_app_eq (exists_underlyingToColoursIso_app (C := qcohMonoidal hm T)
    (D := qcohMonoidal hm S) (isSymMonFunctor_pullback hm f) K)

end

attribute [local instance] Hom.monoid Hom.commMonoid

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {S : Type*} [Category* S] {G : S ⥤ Prestack k}
  {U E Z : S} {d : E ⟶ U} [CartesianMonoidalCategory S] [BraidedCategory S] [MonObj U]
  [IsCommMonObj U]

/-- **Maps of sheaves from an exterior power** of a colour, for any pullbacks of colours that agree
with those of sheaves. -/
theorem exists_equiv_of_isStrict (F : TensorPullback (ColoursQCoh hm)) (hF : F.IsStrict)
    [HasConvolution (F.along G) U] {p : 𝟙_ S ⟶ E} (hp : p ≫ d = 1) {I : Type*} {l : List I}
    (hl : l.Nodup) {q : I → (Z ⟶ E)}
    (hq : ∀ T, Function.Bijective fun (f : T ⟶ Z) (j : {j // j ∈ l}) => f ≫ q j) {e : Z ⟶ U}
    (he : (l.map fun j => q j ≫ d).prod = e) {o : 𝟙_ S ⟶ Z} (ho : ∀ j, o ≫ q j = p)
    (he₁ : o ≫ e = 1) {X Y B X₁ : Prestack k} {t : G.obj Z ⟶ Y} {s : Y ⟶ X}
    {b₀ : point k ⟶ G.obj (𝟙_ S)} {z : point k ⟶ Y} (hz : (b₀ ≫ G.map o) ≫ t = z)
    {y : point k ⟶ X} (hy : z ≫ s = y) {m : I → (Y ⟶ B)} {m₀ : G.obj E ⟶ B}
    (hm₀ : ∀ j, G.map (q j) ≫ m₀ = t ≫ m j) {c : I → (X ⟶ X₁)} {c₀ : G.obj E ⟶ X₁}
    (hc₀ : ∀ j, G.map (q j) ≫ c₀ = t ≫ s ≫ c j) {O : ColoursQCoh hm B} {C : ColoursQCoh hm X₁}
    (h : HasPush (F.along G) d ((F.map m₀).obj O ⊗ (F.map c₀).obj C) (toColours hm (G.obj U)))
    {vT : point k ⟶ B} (hv : b₀ ≫ G.map p ≫ m₀ = vT) (hv' : ∀ j, z ≫ m j = vT)
    {uT : point k ⟶ X₁} (hu : b₀ ≫ G.map p ≫ c₀ = uT) (hu' : ∀ j, y ≫ c j = uT)
    {n : point k ⟶ G.obj U} (hn : b₀ ≫ G.map 1 = n) (hn' : (b₀ ≫ G.map o) ≫ G.map e = n)
    (ζ : hoPull s ⋙ hoPull z ≅ hoPull y) (hζ : ∀ K, ∃ e, ζ.hom.app K = eqToHom e)
    (ω : ∀ {X Y : Prestack k} (f : X ⟶ Y), hoPull f ⋙ toColours hm X ≅ toColours hm Y ⋙ F.map f)
    (hω : ∀ {X Y : Prestack k} (f : X ⟶ Y) (K), ∃ e, (ω f).hom.app K = eqToHom e)
    {Φ : StableHomotopy (isStableCategory_qcoh X) ⥤ StableHomotopy (isStableCategory_qcoh Y)}
    (θ : Φ ⋙ toColours hm Y ≅ (hoPull s ⋙ toColours hm Y) ⋙ tensorLeft (exteriorPower F m O l))
    {K A : StableHomotopy (isStableCategory_qcoh X)}
    (κ : (toColours hm X).obj K ≅ exteriorPower F c C l)
    {M : StableHomotopy (isStableCategory_qcoh Y)}
    {N : StableHomotopy (isStableCategory_qcoh (G.obj U))} (a : Φ.obj A ⟶ M)
    (ha : ∀ B, Function.Bijective fun φ : B ⟶ A => Φ.map φ ≫ a)
    (b : (hoPull t).obj M ⟶ (hoPull (G.map e)).obj N)
    (hb : ∀ B, Function.Bijective fun φ : B ⟶ M => (hoPull t).map φ ≫ b)
    {W : StableHomotopy (isStableCategory_qcoh (point k))} (i : (toColours hm _).obj W ≅ 𝟙_ _)
    {r : (hoPull z).obj M ⟶ (hoPull n).obj N}
    (hr : Arrow.mk r = Arrow.mk ((hoPull (b₀ ≫ G.map o)).map b)) :
    letI := convolution (F.along G) (toColours hm (G.obj U))
    ∃ β : (K ⟶ A) ≃ (tensorPow h.push l.length ⟶ N),
      ∀ φ (v : I → (𝟙_ (ColoursQCoh hm (G.obj (𝟙_ S))) ⟶ (F.map (G.map p ≫ m₀)).obj O))
        (u : I → (𝟙_ (ColoursQCoh hm (G.obj (𝟙_ S))) ⟶ (F.map (G.map p ≫ c₀)).obj C)),
        (toColours hm (point k)).preimage (i.hom ≫ exteriorVector (F.map y)
            (fun j => moveVector F hu (hu' j) (u j)) l ≫ (F.map y).map κ.inv ≫ (ω y).inv.app K) ≫
              (hoPull y).map φ ≫ (tensorVector ζ (ω z) θ (exteriorVector (F.map z)
                (fun j => moveVector F hv (hv' j) (v j)) l)).app A ≫ (hoPull z).map a ≫ r =
          unitMapValue hn i ((ω n).inv.app N) ((unitPow l.length fun j => h.coeff hp
            (vectorMul ((F.along G).map p) (v (l.get j) ≫ (F.comp rfl).inv.app O)
              (u (l.get j) ≫ (F.comp rfl).inv.app C))) ≫ β φ) := by
  refine exists_sheafEquiv hp hl hq he ho he₁ hz hy hm₀ hc₀ h hv hv' hu hu' hn hn' ζ (ω s) (ω z)
    (ω y) (fun K => app_comp_of_eqToHom ζ (F.comp hy) (ω s) (ω z) (ω y) K (hζ K)
      (hF hy _) (hω s K) (hω z _) (hω y K)) θ κ a ha
    ((ω t).inv.app M ≫ (toColours hm _).map b ≫ (ω (G.map e)).hom.app N) (fun B => ?_) i
    ((ω n).inv.app N) (Arrow.mk_injective _ _ ?_)
  · refine (congrArg Function.Bijective (funext fun φ => ?_)).mp
      (((ω (G.map e)).app N).homToEquiv.bijective.comp
        ((couniversal_iff_of_equivalences (ω t).symm b).2 hb B))
    simp
  · have h₁ : Arrow.mk ((ω t).inv.app M ≫ (toColours hm _).map b ≫ (ω (G.map e)).hom.app N) =
        Arrow.mk ((toColours hm _).map b) :=
      arrowMk_comp_eq _ (exists_inv_app_eq (hω t M)) (hω (G.map e) N)
    have h₂ : Arrow.mk ((toColours hm _).map ((hoPull (b₀ ≫ G.map o)).map b)) =
        Arrow.mk ((F.map (b₀ ≫ G.map o)).map ((toColours hm _).map b)) :=
      arrowMk_map_eq_map (ω (b₀ ≫ G.map o)) (hω _) b
    exact (congrArg (toColours hm _).mapArrow.obj hr).trans (h₂.trans
      ((congrArg (F.map _).mapArrow.obj h₁).symm.trans ((arrowMk_mapAt hF hz hn' _).symm.trans
        (arrowMk_comp_eq _ (hω z M) (exists_inv_app_eq (hω n N))).symm)))

/-- **Maps of quasi-coherent sheaves from an exterior power** of a colour are the maps from a power
of its push-forward, with the same values at a point. -/
theorem exists_prestackEquiv [HasConvolution ((colourPullbacks hm).along G) U] {p : 𝟙_ S ⟶ E}
    (hp : p ≫ d = 1) {I : Type*} {l : List I} (hl : l.Nodup) {q : I → (Z ⟶ E)}
    (hq : ∀ T, Function.Bijective fun (f : T ⟶ Z) (j : {j // j ∈ l}) => f ≫ q j) {e : Z ⟶ U}
    (he : (l.map fun j => q j ≫ d).prod = e) {o : 𝟙_ S ⟶ Z} (ho : ∀ j, o ≫ q j = p)
    (he₁ : o ≫ e = 1) {X Y B X₁ : Prestack k} {t : G.obj Z ⟶ Y} {s : Y ⟶ X}
    {b₀ : point k ⟶ G.obj (𝟙_ S)} {z : point k ⟶ Y} (hz : (b₀ ≫ G.map o) ≫ t = z)
    {y : point k ⟶ X} (hy : z ≫ s = y) {m : I → (Y ⟶ B)} {m₀ : G.obj E ⟶ B}
    (hm₀ : ∀ j, G.map (q j) ≫ m₀ = t ≫ m j) {c : I → (X ⟶ X₁)} {c₀ : G.obj E ⟶ X₁}
    (hc₀ : ∀ j, G.map (q j) ≫ c₀ = t ≫ s ≫ c j) {O : ColoursQCoh hm B} {C : ColoursQCoh hm X₁}
    (h : HasPush ((colourPullbacks hm).along G) d
      ((pullbackColourMap hm m₀).obj O ⊗ (pullbackColourMap hm c₀).obj C) (toColours hm (G.obj U)))
    {vT : point k ⟶ B} (hv : b₀ ≫ G.map p ≫ m₀ = vT) (hv' : ∀ j, z ≫ m j = vT)
    {uT : point k ⟶ X₁} (hu : b₀ ≫ G.map p ≫ c₀ = uT) (hu' : ∀ j, y ≫ c j = uT)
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
      ∀ φ (v : I → (𝟙_ _ ⟶ (pullbackColourMap hm (G.map p ≫ m₀)).obj O))
        (u : I → (𝟙_ _ ⟶ (pullbackColourMap hm (G.map p ≫ c₀)).obj C)),
        pointVector hm κ (exteriorVector (pullbackColourMap hm y)
            (fun j => moveVector (colourPullbacks hm) hu (hu' j) (u j)) l) ≫ (hoPull y).map φ ≫
              (tensorVector (hoPullComp hy) (toColoursPull hm z) θ
                (exteriorVector (pullbackColourMap hm z)
                  (fun j => moveVector (colourPullbacks hm) hv (hv' j) (v j)) l)).app A ≫
                    (hoPull z).map a ≫ r =
          unitMapValue hn (nonempty_toColours_unitObject_iso hm (point k)).some
            ((toColoursPull hm n).inv.app N) ((unitPow l.length fun j => h.coeff hp
              (vectorMul (((colourPullbacks hm).along G).map p)
                (v (l.get j) ≫ ((colourPullbacks hm).comp rfl).inv.app O)
                (u (l.get j) ≫ ((colourPullbacks hm).comp rfl).inv.app C))) ≫ β φ) :=
  exists_equiv_of_isStrict (colourPullbacks hm) (isStrict_colourPullbacks hm) hp hl hq he ho
    he₁ hz hy hm₀ hc₀ h hv hv' hu hu' hn hn' (hoPullComp hy) (exists_hoPullComp_app hy)
    (toColoursPull hm) (exists_toColoursPull_app hm) θ κ a ha b hb _ hr

end SatakeTheory.CoarseFunctor

end
