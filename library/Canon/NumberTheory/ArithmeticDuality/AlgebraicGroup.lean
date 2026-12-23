import Canon.AlgebraicGeometry.Sites.TorsorSheaf
import Canon.AlgebraicGeometry.Variety.Basic
import Mathlib.NumberTheory.NumberField.AdeleRing
import Canon.NumberTheory.ArithmeticDuality.PoitouTate

universe w' w v v' u u'

open CategoryTheory Limits Opposite

noncomputable section

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] {L : D ⥤ C} {R : C ⥤ D}

/-- The pullback of a `1`-cocycle `γ` of `G` on `{Uᵢ}` along an adjunction `L ⊣ R`: the cocycle
`(R^*γ)_{ij}(a, b) = γ_{ij}(a♭, b♭)` of `G ∘ L` on `{R Uᵢ}`, where `a♭ : L T ⟶ Uᵢ` is the adjoint
of `a : T ⟶ R Uᵢ`. For `Over.map f ⊣ Over.pullback f` it is base change of cocycles along `f`.
Original citation: Poonen (2017), Rational points on varieties.
See more: Gille, Introduction to reductive group schemes over rings, §15.1 (Non-abelian cohomology).
Catalogue: nt-con-tate-shafarevich-group. -/
def PresheafOfGroups.OneCocycle.pullbackAdj (adj : L ⊣ R) {G : Cᵒᵖ ⥤ GrpCat.{w}} {I : Type w'}
    {U : I → C} (γ : OneCocycle G U) : OneCocycle (L.op ⋙ G) (fun i => R.obj (U i)) where
  ev i j T a b := γ.ev i j ((adj.homEquiv _ _).symm a) ((adj.homEquiv _ _).symm b)
  ev_precomp i j T T' ψ a b := by
    change G.map (L.map ψ).op _ = _
    rw [γ.ev_precomp, adj.homEquiv_naturality_left_symm, adj.homEquiv_naturality_left_symm]
  ev_trans i j k T a b c := γ.ev_trans _ _ _ _ _ _

/-- The covering family `{R Uᵢ}` of the final object of `D` obtained from a covering family
`{Uᵢ}` of the final object of `C`, when `L ⊣ R` and `L` is cocontinuous.
Original citation: Poonen (2017), Rational points on varieties.
See more: Gille, Introduction to reductive group schemes over rings, §15.1 (Non-abelian cohomology).
Catalogue: nt-con-tate-shafarevich-group. -/
def GrothendieckTopology.CoveringFamily.pullbackAdj (adj : L ⊣ R) {J : GrothendieckTopology C}
    (K : GrothendieckTopology D) [L.IsCocontinuous K J] (𝒰 : J.CoveringFamily.{w'}) :
    K.CoveringFamily.{w'} :=
  ⟨⟨𝒰.obj.I, fun i => R.obj (𝒰.obj.obj i)⟩, fun T => K.superset_covering
    (by
      intro W g ⟨i, ⟨h⟩⟩
      exact ⟨i, ⟨adj.homEquiv _ _ h⟩⟩)
    (L.cover_lift K J (𝒰.property (L.obj T)))⟩

/-- The pullback `Ȟ¹(C, G) → Ȟ¹(D, G ∘ L)` of Čech classes along an adjunction `L ⊣ R` of sites
with `L` cocontinuous: `[γ]` on `{Uᵢ}` goes to `[R^*γ]` on `{R Uᵢ}`; cohomologous cocycles
(by `α`) go to cohomologous ones (by `α_i ∘ ε`), and refinements to refinements.
Original citation: Poonen (2017), Rational points on varieties.
See more: Gille, Introduction to reductive group schemes over rings, §15.1 (Non-abelian cohomology).
Catalogue: nt-con-tate-shafarevich-group. -/
def GrothendieckTopology.cechH1PullbackAdj (adj : L ⊣ R) (J : GrothendieckTopology C)
    (K : GrothendieckTopology D) [L.IsCocontinuous K J] (G : Cᵒᵖ ⥤ GrpCat.{w}) :
    J.cechH1.{w'} G → K.cechH1.{w'} (L.op ⋙ G) :=
  (J.cechH1Diagram G).descColimitType
    { pt := K.cechH1.{w'} (L.op ⋙ G)
      ι := fun 𝒰 => (K.cechH1Diagram (L.op ⋙ G)).ιColimitType
          (op (CoveringFamily.pullbackAdj adj K 𝒰.unop)) ∘
        Quot.map (PresheafOfGroups.OneCocycle.pullbackAdj adj) (by
          rintro γ₁ γ₂ ⟨α, h⟩
          refine ⟨fun i => G.map (adj.counit.app _).op (α i), fun i j T a b => ?_⟩
          have h' := h i j ((adj.homEquiv _ _).symm a) ((adj.homEquiv _ _).symm b)
          have e : ∀ {X : C} (c : T ⟶ R.obj X) (y : G.obj (op X)),
              G.map (L.map c).op (G.map (adj.counit.app X).op y) =
                G.map ((adj.homEquiv _ _).symm c).op y := by
            intro X c y
            change _ = G.map (L.map c ≫ adj.counit.app X).op y
            rw [op_comp, Functor.map_comp]
            rfl
          exact ((congrArg (· * _) (e a (α i))).trans h').trans
            (congrArg (_ * ·) (e b (α j)).symm))
      ι_naturality := fun {j j'} f => funext fun x => by
        obtain ⟨γ⟩ := x
        change (K.cechH1Diagram (L.op ⋙ G)).ιColimitType
            (op (CoveringFamily.pullbackAdj adj K j'.unop))
            (Quot.mk _ ((PresheafOfGroups.OneCocycle.comap f.unop.hom γ).pullbackAdj adj)) =
          (K.cechH1Diagram (L.op ⋙ G)).ιColimitType (op (CoveringFamily.pullbackAdj adj K j.unop))
            (Quot.mk _ (γ.pullbackAdj adj))
        refine Eq.trans ?_ ((K.cechH1Diagram (L.op ⋙ G)).ιColimitType_map
          (ObjectProperty.homMk (X := CoveringFamily.pullbackAdj adj K j'.unop)
            (Y := CoveringFamily.pullbackAdj adj K j.unop)
            ⟨f.unop.hom.f, fun i => R.map (f.unop.hom.φ i)⟩).op _)
        refine congrArg _ (Quot.sound ⟨1, fun i i' T a b => ?_⟩)
        simp only [PresheafOfGroups.Cochain₀.one_apply, map_one, one_mul, mul_one]
        exact congrArg₂ (fun a b => γ.ev _ _ a b)
          (adj.homEquiv_naturality_right_symm a (f.unop.hom.φ i)).symm
          (adj.homEquiv_naturality_right_symm b (f.unop.hom.φ i')).symm }

end CategoryTheory

namespace AlgebraicGeometry.Scheme

open NumberField IsDedekindDomain

/-- Original citation: Poonen (2017), Rational points on varieties. See more: Gille, Introduction to reductive group schemes over rings, §15.1 (Non-abelian
cohomology).
Catalogue: nt-con-tate-shafarevich-group. -/
def fppfH1BaseChange {k : Type u} [Field k] (G : Over (Spec (.of k))) [GrpObj G] (L : Type u)
    [CommRing L] [Algebra k L] :
    fppfH1 (Spec (.of k)) G → (fppfTopology.over (Spec (.of L))).cechH1.{u}
      ((Over.map (Spec.map (CommRingCat.ofHom (algebraMap k L)))).op ⋙ yonedaGrpObj G) :=
  GrothendieckTopology.cechH1PullbackAdj (Over.mapPullbackAdj _) _ _ _

variable {K : Type u} [Field K] [NumberField K] (G : Over (Spec (.of K))) [GrpObj G]

/-- The localization map (5.12.28) `H¹(K,G) → ∏_v H¹(K_v,G)` over all places of the number field
`K`: the archimedean places `w` (completion `K_w`) and the finite places `v` (`K_v`).
Original citation: Poonen (2017), Rational points on varieties.
See more: Gille, Introduction to reductive group schemes over rings, §15.1 (Non-abelian cohomology).
Catalogue: nt-con-tate-shafarevich-group. -/
def fppfH1Localization : fppfH1 (Spec (.of K)) G →
    (∀ w : InfinitePlace K, (fppfTopology.over (Spec (.of w.Completion))).cechH1.{u}
      ((Over.map (Spec.map (CommRingCat.ofHom (algebraMap K w.Completion)))).op ⋙
        yonedaGrpObj G)) ×
    ∀ v : HeightOneSpectrum (𝓞 K), (fppfTopology.over (Spec (.of (v.adicCompletion K)))).cechH1.{u}
      ((Over.map (Spec.map (CommRingCat.ofHom (algebraMap K (v.adicCompletion K))))).op ⋙
        yonedaGrpObj G) :=
  fun x => (fun w => fppfH1BaseChange G w.Completion x,
    fun v => fppfH1BaseChange G (v.adicCompletion K) x)

/-- The Tate–Shafarevich set `Ш¹(K,G) = ker(H¹(K,G) → ∏_v H¹(K_v,G))`: the classes trivial at
every place of `K`, i.e. the torsors with a `K_v`-point for every `v`. A pointed set.
Original citation: Poonen (2017), Rational points on varieties.
See more: Gille, Introduction to reductive group schemes over rings, §15.1 (Non-abelian cohomology).
Catalogue: nt-con-tate-shafarevich-group. -/
def tateShafarevichSet : Set (fppfH1 (Spec (.of K)) G) :=
  {x | fppfH1Localization G x = 1}

/-- The `S`-relative Tate–Shafarevich set `Ш¹_S(K,G) = ker(H¹(K,G) → ∏_{v ∉ S} H¹(K_v,G))` for
a finite set `S` of places: the classes trivial at every place outside `S`.
Original citation: Poonen (2017), Rational points on varieties, §5.12.8.
See more: Conrad, Finiteness theorems for algebraic groups over function fields, §1.2; Theorem 1.3.3
(i).
Catalogue: nt-con-s-relative-tate-shafarevich-set-1-s-k-g. -/
def sTateShafarevichSet (S : Finset (InfinitePlace K ⊕ HeightOneSpectrum (𝓞 K))) :
    Set (fppfH1 (Spec (.of K)) G) :=
  {x | (∀ w : InfinitePlace K, Sum.inl w ∉ S → fppfH1BaseChange G w.Completion x = 1) ∧
    ∀ v : HeightOneSpectrum (𝓞 K), Sum.inr v ∉ S → fppfH1BaseChange G (v.adicCompletion K) x = 1}

end AlgebraicGeometry.Scheme

end
