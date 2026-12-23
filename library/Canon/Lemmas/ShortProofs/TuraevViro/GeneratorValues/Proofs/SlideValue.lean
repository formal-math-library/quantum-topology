/-
The band values of a surface after a slide, carried from another surface.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.Proofs.ClassStable
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.SlideRows
import Canon.Lemmas.ShortProofs.TuraevViro.Projector.Naturality

/-!
# Values of a slide carried by a cobordism

A triangulated surface has two bands, with given values after the state sum maps of the
cobordisms from a first surface, whose rims differ by a slide.  The maps commute with the operators
of the cylinders, so on the image of the operator of the first surface the two values read in the
row of the discs agree up to the weights of the two sides of the triangle.

## Main results

* `exists_slide_values`: **the two values.**
-/

open CategoryTheory hiding SimpleClass
open MonoidalCategory Autonomous TensorCat StateSum StringNet PreAbstractSimplicialComplex
open Set Function Manifold TuraevViro BordismB TriangulationB AbstractSimplicialComplex
open ShortProofs.TuraevViro
open TuraevViro.Excision (leftDualColours)
open scoped Manifold

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

open TreeShape

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C] {ι : Type} [Fintype ι]
  (Y : ι → Center C)
  (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (SimpleClass.dual k i) = r i) ∧ r (SimpleClass.unit k C) = 1})
  (D : {D : k // TensorCat.IsGlobalDimension k C D})
  {Rm₁ Rm₂ κ₁ κ₂ : Type} [Finite Rm₁] [Finite Rm₂] [Fintype κ₁] [Fintype κ₂] [Nonempty κ₁]
  [Nonempty κ₂] {S₁ : BandShape C Rm₁ κ₁} {S₂ : BandShape C Rm₂ κ₂} {idx₁ : κ₁ → ι}
  {idx₂ : κ₂ → ι} {pair₁ : Rm₁ → Rm₁} {pair₂ : Rm₂ → Rm₂} {b₁ : Rm₁} {b₂ : Rm₂}
  {V : Type*} {ΓV₁ ΓV₂ : Set (V × V)} {jV₁ : Rm₁ → V × V} {jV₂ : Rm₂ → V × V}
  {N : ClosedOrientedManifold 1} {reversed : Bool} {p : ι → N.carrier}
  {S₀ S : BordismB (ClosedOrientedManifold.empty 1) N} {W : TwoBordism S₀ S}
  {T₀ : SurfaceTriangulation reversed S₀ p}
  {F₁ : (∀ lam q, 𝟙_ C ⟶ S₁.rootObj lam q) →
    (∀ lam i, (𝟙_ C ⟶ S₁.discObj lam i) →ₗ[k] k) → (T₀.closure.space k Y →ₗ[k] k)}
  {F₂ : (∀ lam q, 𝟙_ C ⟶ S₂.rootObj lam q) →
    (∀ lam i, (𝟙_ C ⟶ S₂.discObj lam i) →ₗ[k] k) → (T₀.closure.space k Y →ₗ[k] k)}
  {T : SurfaceTriangulation reversed S p} {ρ : Fin T.triangulation.numVertices → V}
  {Γ : Set T.triangulation.complex.toPreAbstractSimplicialComplex.OrdEdge}

open Classical in
/-- **The values of a slide.**  `T` has the two bands with the values `F₁`, `F₂` from `T₀`; the
dart lists `PQ`, `CH` are those of the arcs of the triangle as the bands see them. -/
theorem exists_slide_values (hD : D.1 ≠ 0)
    (hf : IsFullSpine T.closure.toMap {f | T.closure.colours Y f = none} Γ)
    (hconn : ∀ d d', T.closure.toMap.component d = T.closure.toMap.component d')
    (hχ : ∀ d, T.closure.toMap.componentEulerChar (T.closure.toMap.component d) = 2)
    (hjoin : ∀ v w, OnSpine T.closure.toMap Γ v → OnSpine T.closure.toMap Γ w →
      Relation.ReflTransGen (fun a b => ∃ d, T.closure.toMap.edge d ∈ Γ ∧
        T.closure.toMap.vert d = a ∧ T.closure.toMap.vert (T.closure.toMap.flip d) = b) v w)
    {j₁ : Rm₁ → T.triangulation.complex.toPreAbstractSimplicialComplex.Dart}
    (h₁ : IsBandIn S₁ T.closure.toMap T.closure.orientation T.closure.base (T.closure.colours Y)
      (labelledEdges T.triangulation.complex.toPreAbstractSimplicialComplex ρ ΓV₁) j₁
      fun i => Sum.inr (idx₁ i))
    (hj₁ : ∀ b, (ρ (j₁ b).1.1, ρ (j₁ b).1.2) = jV₁ b)
    {j₂ : Rm₂ → T.triangulation.complex.toPreAbstractSimplicialComplex.Dart}
    (h₂ : IsBandIn S₂ T.closure.toMap T.closure.orientation T.closure.base (T.closure.colours Y)
      (labelledEdges T.triangulation.complex.toPreAbstractSimplicialComplex ρ ΓV₂) j₂
      fun i => Sum.inr (idx₂ i))
    (hj₂ : ∀ b, (ρ (j₂ b).1.1, ρ (j₂ b).1.2) = jV₂ b) (hρ : Injective ρ)
    (hv₁ : HasBandValue W T₀ Y r D S₁ idx₁ ΓV₁ jV₁ F₁ T ρ)
    (hv₂ : HasBandValue W T₀ Y r D S₂ idx₂ ΓV₂ jV₂ F₂ T ρ)
    (hp₁ : ∀ b, pair₁ b ≠ b → T.closure.toMap.flip (j₁ b) = j₁ (pair₁ b))
    (hp₁' : ∀ b, pair₁ b = b →
      T.closure.colours Y (T.closure.toMap.face (T.closure.toMap.flip (j₁ b))) ≠ none)
    (hp₂ : ∀ b, pair₂ b ≠ b → T.closure.toMap.flip (j₂ b) = j₂ (pair₂ b))
    (hp₂' : ∀ b, pair₂ b = b →
      T.closure.colours Y (T.closure.toMap.face (T.closure.toMap.flip (j₂ b))) ≠ none)
    {q a r₀ c : TreeShape} {Wq W₁ aq R : List (List Rm₁)} {AP AQ : List Rm₁} {cs₁ : List κ₁}
    {segs₁ : List (List Rm₁)}
    (hrim₁ : IsSubdividedRim S₁ pair₁ b₁ (q.append (spike (spike a r₀) c)) (aq ++ AP :: AQ :: R)
      cs₁ segs₁)
    (hsegs₁ : segs₁ = Wq ++ AP :: W₁) (hWq : Wq.length = q.len 0) (hq : q.len 0 ≠ 0)
    {Vq W₂ aq' R₁' R₂' : List (List Rm₂)} {AP' CH : List Rm₂} {cs₂ : List κ₂}
    {segs₂ : List (List Rm₂)}
    (hrim₂ : IsSubdividedRim S₂ pair₂ b₂ (q.append (spike a (spike r₀ c)))
      (aq' ++ CH :: (R₁' ++ AP' :: R₂')) cs₂ segs₂)
    (hsegs₂ : segs₂ = Vq ++ CH :: W₂) (hVq : Vq.length = q.len 0)
    (hpaths : (aq ++ AP :: R).map (·.map j₁) = (aq' ++ AP' :: (R₁' ++ R₂')).map (·.map j₂))
    (hdiscs : cs₂.map idx₂ = cs₁.map idx₁) (hP : AP ≠ []) (hQ : AQ ≠ []) (hL : CH ≠ [])
    (hlong : AP.tail ≠ [])
    (hsub₁ : labelledEdges T.triangulation.complex.toPreAbstractSimplicialComplex ρ ΓV₁ ⊆ Γ)
    (hsub₂ : labelledEdges T.triangulation.complex.toPreAbstractSimplicialComplex ρ ΓV₂ ⊆ Γ)
    (hΓ : ∀ x, T.closure.toMap.edge x ∈ Γ ↔ T.closure.toMap.edge x ∈
        labelledEdges T.triangulation.complex.toPreAbstractSimplicialComplex ρ ΓV₁ ∨
      x ∈ CH.map j₂ ∨ T.closure.toMap.flip x ∈ CH.map j₂)
    (hΓ₂ : ∀ x, T.closure.toMap.edge x ∈
        labelledEdges T.triangulation.complex.toPreAbstractSimplicialComplex ρ ΓV₂ ↔
      T.closure.toMap.edge x ∈ Γ ∧ x ∉ AQ.map j₁ ∧ T.closure.toMap.flip x ∉ AQ.map j₁)
    (hCH : ∀ b ∈ CH, T.closure.toMap.edge (j₂ b) ∉
      labelledEdges T.triangulation.complex.toPreAbstractSimplicialComplex ρ ΓV₁)
    (hoff : ∀ b ∈ CH.tail, ¬OnSpine T.closure.toMap
      (labelledEdges T.triangulation.complex.toPreAbstractSimplicialComplex ρ ΓV₁)
      (T.closure.toMap.vert (j₂ b)))
    (hvL : T.closure.toMap.vert (j₂ (CH.head hL)) ≠
      T.closure.toMap.vert (T.closure.toMap.flip (j₂ (CH.getLast hL))))
    (hvQ : T.closure.toMap.vert (j₁ (AQ.head hQ)) ≠
      T.closure.toMap.vert (T.closure.toMap.flip (j₁ (AQ.getLast hQ))))
    (hjP : IsNextIn T.closure.toMap Γ (j₁ (AP.head hP)) (j₂ (CH.head hL)))
    (hjQ : IsNextIn T.closure.toMap Γ (j₁ (AQ.head hQ))
      (T.closure.toMap.flip (j₁ (AP.getLast hP))))
    (hjL : IsNextIn T.closure.toMap Γ (T.closure.toMap.flip (j₂ (CH.getLast hL)))
      (T.closure.toMap.flip (j₁ (AQ.getLast hQ))))
    {x : T₀.closure.space k Y}
    (hx : x ∈ LinearMap.range (T₀.closure.projector k Y ⟨r.1, r.2.1⟩)) :
    ∃ (σ₁ τ₁ : Rm₁ → Rm₁) (d₁ : Rm₁ → κ₁) (l₁ : List Rm₁)
      (σ₂ τ₂ : Rm₂ → Rm₂) (d₂ : Rm₂ → κ₂) (l₂ : List Rm₂),
      l₁ = ((cs₁.map fun i => (S₁.side i).reverse).map fun A => A.tail.reverse).flatten ++
        ((AQ :: (aq ++ AP :: R)).map fun A => A.tail.reverse).flatten ∧
      l₂ = ((cs₂.map fun i => (S₂.side i).reverse).map fun A => A.tail.reverse).flatten ++
        ((CH :: (aq' ++ AP' :: (R₁' ++ R₂'))).map fun A => A.tail.reverse).flatten ∧
      IsTreePathShape { S₁ with sign := rimSign pair₁ (aq ++ AP :: AQ :: R) } pair₁ l₁ b₁
        (q.append (spike (spike a r₀) c)) σ₁ τ₁ d₁ ∧
      IsTreePathShape { S₂ with sign := rimSign pair₂ (aq' ++ CH :: (R₁' ++ AP' :: R₂')) } pair₂
        l₂ b₂ (q.append (spike a (spike r₀ c))) σ₂ τ₂ d₂ ∧
      ((q.append (spike (spike a r₀) c)).leaves σ₁ b₁).map d₁ = cs₁ ∧
      ((q.append (spike a (spike r₀ c))).leaves σ₂ b₂).map d₂ = cs₂ ∧
      let z₁ := fun b => treeColour (leftDualColours (fun i => some (S₁.colour i)) (d₁ b))
      let z₂ := fun b => treeColour (leftDualColours (fun i => some (S₂.colour i)) (d₂ b))
      ∃ (f₁ : 𝟙_ C ⟶ ((q.append (spike (spike a r₀) c)).block σ₁ z₁ b₁).1)
        (f₂ : 𝟙_ C ⟶ ((q.append (spike a (spike r₀ c))).block σ₂ z₂ b₂).1)
        (e : ((q.append (spike (spike a r₀) c)).leaves σ₁ b₁).map z₁ =
          ((q.append (spike a (spike r₀ c))).leaves σ₂ b₂).map z₂),
        IsBandTreeValue k ⟨r.1, r.2.1⟩ D.1⁻¹ S₁ pair₁ b₁ (rimSign pair₁ (aq ++ AP :: AQ :: R)) l₁
            (q.append (spike (spike a r₀) c)) (fun g θ => F₁ g θ x) _ f₁ ∧
          IsBandTreeValue k ⟨r.1, r.2.1⟩ D.1⁻¹ S₂ pair₂ b₂
            (rimSign pair₂ (aq' ++ CH :: (R₁' ++ AP' :: R₂'))) l₂
            (q.append (spike a (spike r₀ c))) (fun g θ => F₂ g θ x) _ f₂ ∧
          D.1⁻¹ ^ CH.tail.length •
              (f₂ ≫ (flatIso σ₂ z₂ (q.append (spike a (spike r₀ c))) b₂).hom.f) =
            D.1⁻¹ ^ AQ.tail.length • (f₁ ≫ ((flatIso σ₁ z₁ (q.append (spike (spike a r₀) c))
              b₁).hom ≫ eqToHom (congrArg (listObj id) e)).f) := by
  obtain ⟨j, hb, hbs, hbj, ⟨K⟩, hbv⟩ := hv₁
  obtain ⟨j', hb', hbs', hbj', -, hbv'⟩ := hv₂
  obtain rfl : j = j₁ := funext fun b => Subtype.ext (Prod.ext
    (hρ (congrArg Prod.fst ((hbj b).trans (hj₁ b).symm)))
    (hρ (congrArg Prod.snd ((hbj b).trans (hj₁ b).symm))))
  obtain rfl : j' = j₂ := funext fun b => Subtype.ext (Prod.ext
    (hρ (congrArg Prod.fst ((hbj' b).trans (hj₂ b).symm)))
    (hρ (congrArg Prod.snd ((hbj' b).trans (hj₂ b).symm))))
  have hy : K.relative.map k Y r D x ∈
      LinearMap.range (T.closure.projector k Y ⟨r.1, r.2.1⟩) := by
    obtain ⟨x', rfl⟩ := hx
    exact ⟨_, LinearMap.congr_fun (projector_comp_map k K.relative Y r D hD) x'⟩
  have hdiscs' : cs₂.map (fun i => (Sum.inr (idx₂ i) :
        T.triangulation.complex.toPreAbstractSimplicialComplex.OrdTriangle ⊕ ι)) =
      cs₁.map fun i => Sum.inr (idx₁ i) := by
    have e := congrArg (List.map (Sum.inr :
      ι → T.triangulation.complex.toPreAbstractSimplicialComplex.OrdTriangle ⊕ ι)) hdiscs
    simpa only [List.map_map, Function.comp_def] using e
  obtain ⟨sgn₁, σ₁, τ₁, d₁, l₁, sgn₂, σ₂, τ₂, d₂, l₂, rfl, rfl, hl₁, hl₂, hS₁, hS₂, hd₁, hd₂,
      f₁, f₂, e, hf₁, hf₂, heq⟩ :=
    exists_slide_rows (categoryDim_ne_zero k D.2 hD) ⟨r.1, r.2.1⟩ D.1⁻¹ hf hconn hχ hjoin
      (fun d => d.2.1) hb hbs hp₁ hp₁' hb' hbs' hp₂ hp₂' hrim₁ hsegs₁ hWq hq hrim₂ hsegs₂ hVq
      hpaths hdiscs' hP hQ hL hlong hsub₁ hsub₂ hΓ hΓ₂ hCH hoff hvL hvQ hjP hjQ hjL hy
  refine ⟨σ₁, τ₁, d₁, l₁, σ₂, τ₂, d₂, l₂, hl₁, hl₂, hS₁, hS₂, hd₁, hd₂, f₁, f₂, e, ?_, ?_, heq⟩
  · convert hf₁ using 2
    funext θ
    exact (LinearMap.congr_fun (hbv K _ θ) x).symm
  · convert hf₂ using 2
    funext θ
    exact (LinearMap.congr_fun (hbv' K _ θ) x).symm

end ShortProofs.TuraevViroExtended

end
