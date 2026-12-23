import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.MoveNaturality
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.PivotColumn
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Flag.NormalCoordinates

/-!
# Direct images for coordinates and pivots

Let an index be a pivot of a web, and let the strands on the left of its vertex have the colour one.
The other entries of its column are coordinates, and their common zeros belong to the open substack
where the diagonal entry of the index is invertible. So direct images for the common zeros of
coordinates give direct images for pivots.

## Main definitions

* `WebsterWilliamson.Web.Pivot.coordinates`: the entries in the column of the index.
* `WebsterWilliamson.QuotientStack.FlagTheory.CoordinateImage`: direct images for the common zeros
  of coordinates.
* `WebsterWilliamson.QuotientStack.FlagTheory.CoordinateImage.pivotImage`: direct images for pivots.
-/

universe w

open Matrix MvPolynomial

noncomputable section

namespace WebsterWilliamson

open QuotientStack

variable {N : ℕ}

namespace Web

variable {V W : Web N}

namespace Pivot

section Coordinates

variable {p : V.Pivot} (hp : Function.Injective (V.edge (V.left p.vertex))) (k : Type) [Field k]
  {J : Finset (Fin N)} (hJ : J = p.rows)

/-- The entries in the column of the index as coordinates. -/
def coordinates : (p.entry k).openPart.Coordinates J.card where
  base := V.edges.stack k
  weight := weights hp k J
  map := column hp k J
  isSmooth_map := isSmooth_column hp k hJ.le
  mem {L} _ _ x hx := by
    subst hJ
    let g := V.points L x p.vertex
    change IsUnit (g.1.1 p.index p.index)
    refine isUnit_iff_ne_zero.2 fun h ↦ ?_
    have h₀ (i : Fin N) : g.1.1 i p.index = 0 := by
      by_cases hi : i ∈ p.rows
      · obtain ⟨j, hj⟩ := (p.rows.orderIsoOfFin rfl).surjective ⟨i, hi⟩
        exact (congrArg (g.1.1 · p.index) congr(($hj).1)).symm.trans (hx j)
      · obtain rfl | hne := eq_or_ne i p.index
        · exact h
        · exact g.2 _ _ fun h ↦ hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, hne, h⟩)
    have h₁ : (g.1⁻¹.1 * g.1.1) p.index p.index = 1 := by
      rw [Units.inv_mul, one_apply_eq]
    rw [mul_apply, Finset.sum_eq_zero fun i _ ↦ by rw [h₀, mul_zero]] at h₁
    exact zero_ne_one h₁

/-- Every character of the quotient stack of a web is that of the web without vertices. -/
theorem exists_inflate_eq (χ : Character (V.stack k)) :
    ∃ ψ : Character (V.edges.stack k), (coordinates hp k hJ).inflate ψ = χ :=
  ⟨⟨fun A _ _ ↦ χ.value A, χ.map_value⟩, rfl⟩

end Coordinates

section Naturality

variable (f : V.Hom W) (p : W.Pivot) (k : Type) [Field k]

/-- The map of the webs without vertices. -/
def edgesMap : V.edges.Hom W.edges where
  vertex := Empty.elim
  edge := f.edge
  left_vertex a := a.elim
  right_vertex a := a.elim
  vertex_eq a := a.elim
  edge_eq := f.edge_eq

theorem isSmooth_edgesMap : ((edgesMap f).map k).IsSmooth :=
  (edgesMap f).isSmooth_map k (fun a : Empty ↦ a.elim) fun a : Empty ↦ a.elim

theorem rows_pullback (hf' : ∀ a i j, W.vertex a i = W.vertex a j →
    V.vertex (f.vertex a) i = V.vertex (f.vertex a) j) : p.rows = (p.pullback f).rows :=
  Finset.filter_congr fun _ _ ↦ and_congr_right fun _ ↦ ⟨hf' _ _ _, f.vertex_eq _ _ _⟩

/-- The map of the open substacks where the diagonal entry of the index is invertible. -/
def pullbackCell : Map ((p.pullback f).cell k) (p.cell k) :=
  (f.map k).restrict fun _ _ _ _ ↦ id

variable {f} (hf : Function.Injective f.vertex)

theorem elimination_comp_pullbackCell : (p.elimination k).comp (pullbackCell f p k) =
    ((p.webMap hf).map k).comp ((p.pullback f).elimination k) := by
  refine Map.ext (fun A _ _ g ↦ rfl) fun A _ _ x ↦ (p.web.points A).injective <| funext fun a ↦
    Subtype.ext <| Units.ext ?_
  obtain rfl | ha := eq_or_ne a p.vertex
  · exact (p.eliminated_vertex _).trans ((p.pullback f).eliminated_vertex x).symm
  · exact congrArg Units.val ((p.eliminated_of_ne _ ha).trans
      ((p.pullback f).eliminated_of_ne x fun h ↦ ha (hf h)).symm)

variable {p} (hp : Function.Injective (W.edge (W.left p.vertex)))

theorem pullback_weight (i : Fin N) : (weight hp k i).pullback ((edgesMap f).map k) =
    weight (p := p.pullback f) (injective_edge_pullback hp f) k i := by
  have h {x x' : V.Edge} (hx : x = x') (i : Fin N) (h₁ h₂) :
      V.edges.strandCharacter k x i h₁ = V.edges.strandCharacter k x' i h₂ := by
    subst hx
    rfl
  exact congrArg₂ (· / ·) (h (f.left_vertex _).symm _ (fun _ h ↦ hp (f.edge_eq _ _ _ h)) _)
    (h (f.right_vertex _).symm _ (fun _ h ↦ p.eq_of_right _ (f.edge_eq _ _ _ h)) _)

theorem map_comp_column {J : Finset (Fin N)} :
    (lineSum.map ((edgesMap f).map k) fun i ↦ pullback_weight k hp (J.orderEmbOfFin rfl i)).comp
      (column (p := p.pullback f) (injective_edge_pullback hp f) k J) =
        (column hp k J).comp (f.map k) :=
  Map.ext (fun _ _ _ _ ↦ rfl) fun _ _ _ _ ↦ Prod.ext (funext nofun) (funext fun _ ↦ rfl)

end Naturality

end Pivot

end Web

namespace QuotientStack.FlagTheory

variable {k R : Type} [Field k] [CommRing R] (T : FlagTheory.{w} k R)

/-- Direct images for the common zeros of coordinates. They are natural, and linear for the classes
of characters. On the restriction of a class, the direct image is the product with the classes of
the coordinates. -/
structure CoordinateImage where
  /-- The direct image. -/
  push {S : QuotientStack k} {U : OpenPart S} {m : ℕ} (D : U.Coordinates m) :
    T.H (Weil.openSubstack U) →ₗ[R] T.H S
  pull_push {S S' : QuotientStack k} {U : OpenPart S} {U' : OpenPart S'} {m : ℕ}
    (D : U.Coordinates m) (D' : U'.Coordinates m) {φ : Map S' S} (hφ : φ.IsSmooth)
    {θ : Map (Weil.openSubstack U') (Weil.openSubstack U)} (hθ : θ.IsSmooth)
    (hc : U.inclusion.comp θ = φ.comp U'.inclusion) {β : Map D'.base D.base} (hβ : β.IsSmooth)
    (hw : ∀ i, (D.weight i).pullback β = D'.weight i)
    (hD : (lineSum.map β hw).comp D'.map = D.map.comp φ) (y : T.H (Weil.openSubstack U)) :
    T.pull hφ (push D y) = push D' (T.pull hθ y)
  push_mul {S : QuotientStack k} {U : OpenPart S} {m : ℕ} (D : U.Coordinates m)
    (ψ : Character D.base) (y : T.H (Weil.openSubstack U)) :
    push D (T.mul ((D.inflate ψ).pullback U.inclusion) y) = T.mul (D.inflate ψ) (push D y)
  push_pull {S : QuotientStack k} {U : OpenPart S} {m : ℕ} (D : U.Coordinates m) (z : T.H S) :
    push D (T.pull U.isSmooth_inclusion z) = T.eval (D.inflate ∘ D.weight) (∏ i, X i) z
  mul_div {S : QuotientStack k} (χ χ' : Character S) : T.mul (χ / χ') = T.mul χ - T.mul χ'

namespace CoordinateImage

open Web.Pivot

variable {T} (I : T.CoordinateImage)

section

variable {V : Web N} {p : V.Pivot} (hp : Function.Injective (V.edge (V.left p.vertex)))
  {J : Finset (Fin N)} (hJ : J = p.rows)

/-- The direct image for a pivot. -/
def pivotPush : T.H (p.web.stack k) →ₗ[R] T.H (V.stack k) :=
  I.push (coordinates hp k hJ) ∘ₗ T.pull (p.isAffineBundle_elimination k).isSmooth

theorem pivotPush_eq {J' : Finset (Fin N)} (hJ' : J' = p.rows) :
    I.pivotPush hp hJ = I.pivotPush hp hJ' := by
  subst hJ hJ'
  rfl

theorem pivotPush_mul {χ : Character (V.stack k)} {χ' : Character (p.web.stack k)}
    (h : ∀ (A : Type) [CommRing A] [Algebra k A] (g : (p.cell k).Group A),
      χ'.value A ((p.elimination k).onGroup A g) =
        χ.value A ((p.entry k).openPart.inclusion.onGroup A g)) (y : T.H (p.web.stack k)) :
    I.pivotPush hp hJ (T.mul χ' y) = T.mul χ (I.pivotPush hp hJ y) := by
  obtain ⟨ψ, rfl⟩ := exists_inflate_eq hp k hJ χ
  refine (congrArg (I.push _) (T.pull_mul (χ := ((coordinates hp k hJ).inflate ψ).pullback
    (p.entry k).openPart.inclusion) (p.isAffineBundle_elimination k).isSmooth h y)).trans ?_
  exact I.push_mul (coordinates hp k hJ) ψ _

include I in
theorem eval_weights :
    T.eval ((coordinates hp k hJ).inflate ∘ (coordinates hp k hJ).weight) (∏ i, X i) =
      T.eval (coordinate hp k) (∏ i : p.Rest, (X (some i.1) - X none)) := by
  let f (i : Fin N) : MvPolynomial (Option (Fin N)) R := X (some i) - X none
  have h : T.eval ((coordinates hp k hJ).inflate ∘ (coordinates hp k hJ).weight) =
      (T.eval (coordinate hp k)).comp (aeval fun j ↦ f (J.orderEmbOfFin rfl j)) :=
    algHom_ext fun j ↦ by
      rw [eval_X, AlgHom.comp_apply, aeval_X, map_sub, eval_X, eval_X, ← I.mul_div]
      rfl
  rw [h, AlgHom.comp_apply, map_prod, Finset.prod_congr rfl fun _ _ ↦ aeval_X ..]
  refine congrArg _ (((J.orderIsoOfFin rfl).toEquiv.prod_comp fun i ↦ f i).trans ?_)
  refine (Finset.prod_coe_sort J f).trans (Finset.prod_subtype _ (fun i ↦ ?_) f)
  rw [hJ, rows, Finset.mem_filter_univ]

theorem pivotPush_eq_eval {y : T.H (p.web.stack k)} {z : T.H (V.stack k)}
    (h : T.pull (p.isAffineBundle_elimination k).isSmooth y =
      T.pull (p.entry k).openPart.isSmooth_inclusion z) :
    I.pivotPush hp hJ y = T.eval (coordinate hp k) (∏ i : p.Rest, (X (some i.1) - X none)) z :=
  (congrArg (I.push (coordinates hp k hJ)) h).trans
    ((I.push_pull _ z).trans congr($(I.eval_weights hp hJ) z))

end

theorem pull_pivotPush {V W : Web N} {f : V.Hom W} (hf : Function.Injective f.vertex)
    (hf' : ∀ a i j, W.vertex a i = W.vertex a j →
      V.vertex (f.vertex a) i = V.vertex (f.vertex a) j) (p : W.Pivot)
    (hp : Function.Injective (W.edge (W.left p.vertex))) (y : T.H (p.web.stack k)) :
    T.pull (f.isSmooth_map k hf hf') (I.pivotPush hp rfl y) =
      I.pivotPush (injective_edge_pullback hp f) (p := p.pullback f) rfl
        (T.pull (p.isSmooth_webMap hf k hf') y) := by
  rw [I.pivotPush_eq (p := p.pullback f) _ rfl (rows_pullback f p hf')]
  have hθ : (pullbackCell f p k).IsSmooth := Map.IsSmooth.restrict (f.isSmooth_map k hf hf') _
  refine (I.pull_push (coordinates hp k rfl) (coordinates (p := p.pullback f)
    (injective_edge_pullback hp f) k (rows_pullback f p hf')) (f.isSmooth_map k hf hf') hθ rfl
      (isSmooth_edgesMap f k) (fun i ↦ pullback_weight k hp _) (map_comp_column k hp) _).trans ?_
  have h : (p.elimination k).IsSmooth := (p.isAffineBundle_elimination k).isSmooth
  have h' : ((p.pullback f).elimination k).IsSmooth :=
    ((p.pullback f).isAffineBundle_elimination k).isSmooth
  have hψ : (((p.webMap hf).map k).comp ((p.pullback f).elimination k)).IsSmooth :=
    Map.IsSmooth.comp (p.isSmooth_webMap hf k hf') @h'
  refine congrArg (I.push _) ?_
  exact (T.pull_pull_of_eq @h @hθ @hψ (elimination_comp_pullbackCell p k hf) y).trans
    (T.pull_pull (p.isSmooth_webMap hf k hf') @h' y).symm

/-- Direct images for coordinates give direct images for pivots. -/
def pivotImage : T.PivotImage (N := N) where
  push _ hp := I.pivotPush hp rfl
  pull_push hf hf' p hp y := I.pull_pivotPush hf hf' p hp y
  push_mul _ hp := fun h y ↦ I.pivotPush_mul hp rfl h y
  push_eq _ hp := fun h ↦ I.pivotPush_eq_eval hp rfl h

end CoordinateImage

end QuotientStack.FlagTheory

end WebsterWilliamson
