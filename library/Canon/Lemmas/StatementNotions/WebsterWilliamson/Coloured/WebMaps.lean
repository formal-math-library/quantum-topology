import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.WebStack
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Flag.Parabolic

/-!
# Maps of the quotient stacks of webs

If an edge ends at a vertex and nowhere else, and has the same blocks, then its group acts simply
transitively on the group of the vertex. So both can be left out. The blocks of an edge are vector
bundles. If an index is split off from a block, the group of the edge becomes the group of the
matrices that preserve a line and a complement in this vector bundle.

## Main definitions

* `WebsterWilliamson.blockSubgroup.block`: a block of a block diagonal matrix.
* `WebsterWilliamson.Web.blockBundle W k x p`: the vector bundle of a block of an edge.

## Main results

* `WebsterWilliamson.Web.Hom.isEquivalence_map`: an edge that ends at one vertex.
* `WebsterWilliamson.Web.Hom.isSplitting_map`: an index that is split off.
-/

open CategoryTheory Matrix

noncomputable section

namespace WebsterWilliamson

variable {N : ℕ}

namespace blockSubgroup

variable {b : Fin N → Fin N} (c : Fin N) {A B : Type*} [CommRing A] [CommRing B]

/-- A block of a block diagonal matrix. -/
def block : blockSubgroup b A →* GL {q // b q = c} A :=
  MonoidHom.toHomUnits
    { toFun g := g.1.1.toBlock (b · = c) (b · = c)
      map_one' := toBlock_one_self _
      map_mul' g h := by
        have h0 : h.1.1.toBlock (fun q ↦ ¬ b q = c) (b · = c) = 0 := Matrix.ext fun i j ↦
          h.2 i j fun hij ↦ i.2 (hij.trans j.2)
        exact (toBlock_mul_eq_add (q := (b · = c)) ..).trans
          (by rw [h0, Matrix.mul_zero, add_zero]) }

theorem block_apply (g : blockSubgroup b A) (i j : {q // b q = c}) :
    (block c g).1 i j = g.1.1 i j := rfl

theorem map_block (f : A →+* B) (g : blockSubgroup b A) :
    GeneralLinearGroup.map f (block c g) = block c (map b f g) := rfl

/-- Every invertible matrix is a block of a block diagonal matrix. -/
theorem surjective_block : Function.Surjective (block (b := b) (A := A) c) := by
  intro h
  let e := Equiv.sumCompl fun q ↦ b q = c
  have he (i : Fin N) (hi : b i = c) : e.symm i = .inl ⟨i, hi⟩ := e.symm_apply_eq.2 rfl
  have he' (i : Fin N) (hi : b i ≠ c) : e.symm i = .inr ⟨i, hi⟩ := e.symm_apply_eq.2 rfl
  obtain ⟨g, hg⟩ : IsUnit (reindexAlgEquiv A A e (fromBlocks h.1 0 0 1)) := by
    refine .map _ ?_
    rw [isUnit_iff_isUnit_det, det_fromBlocks_zero₂₁, det_one, mul_one]
    exact (isUnit_iff_isUnit_det _).1 h.isUnit
  have hg (i j : Fin N) : g.1 i j = (fromBlocks h.1 0 0 1 : Matrix _ _ A) (e.symm i) (e.symm j) :=
    congr($hg i j)
  refine ⟨⟨g, fun i j hij ↦ ?_⟩, Units.ext (Matrix.ext fun i j ↦ ?_)⟩
  · rw [hg]
    by_cases hi : b i = c <;> by_cases hj : b j = c
    · exact (hij (hi.trans hj.symm)).elim
    · rw [he i hi, he' j hj, fromBlocks_apply₁₂, Matrix.zero_apply]
    · rw [he' i hi, he j hj, fromBlocks_apply₂₁, Matrix.zero_apply]
    · rw [he' i hi, he' j hj, fromBlocks_apply₂₂, one_apply_ne]
      exact fun h ↦ hij (congrArg (fun q ↦ b q.1) h)
  · rw [block_apply, hg, he _ i.2, he _ j.2, fromBlocks_apply₁₁]

end blockSubgroup

namespace Web

variable (W : Web N) (k : Type) [CommRing k]

/-- The vector bundle of a block of an edge. -/
def blockBundle (x : W.Edge) (c : Fin N) : (W.stack k).VectorBundle {q // W.edge x q = c} where
  value A _ _ := (blockSubgroup.block c).comp ((Pi.evalMonoidHom _ x).comp (W.group A).toMonoidHom)
  map_value _ _ := rfl

theorem surjective_value_blockBundle (x : W.Edge) (c : Fin N) (A : Type) [CommRing A]
    [Algebra k A] : Function.Surjective ((W.blockBundle k x c).value A) := by
  classical
  intro h
  obtain ⟨g, rfl⟩ := blockSubgroup.surjective_block c h
  exact ⟨(W.group A).symm (Pi.mulSingle x g), congrArg (blockSubgroup.block c)
    (Pi.mulSingle_eq_same (M := fun y ↦ blockSubgroup (W.edge y) A) x g)⟩

namespace Hom

variable {W} {W' : Web N} (f : W.Hom W') {k}

section Vertices

variable {f} (hv : ∀ a p q,
  W'.vertex a p = W'.vertex a q → W.vertex (f.vertex a) p = W.vertex (f.vertex a) q)
include hv

/-- A map of webs that leaves out vertices and does not change the others is surjective on the
points. -/
theorem surjective_onPoints (h : Function.Injective f.vertex) (A : Type) [CommRing A]
    [Algebra k A] : Function.Surjective ((f.map k).onPoints (A := A)) := by
  intro y
  have key (b : W.Vertex) : ∃ z : blockSubgroup (W.vertex b) A,
      ∀ a, f.vertex a = b → z.1 = (W'.points A y a).1 := by
    by_cases hb : ∃ a, f.vertex a = b
    · obtain ⟨a, rfl⟩ := hb
      exact ⟨blockSubgroup.inclusion A (hv a) (W'.points A y a), fun a' ha ↦ by rw [h ha]; rfl⟩
    · exact ⟨1, fun a ha ↦ (hb ⟨a, ha⟩).elim⟩
  choose z hz using key
  exact ⟨(W.points A).symm z, (W'.points A).injective (funext fun a ↦ Subtype.ext (hz _ a rfl))⟩

/-- A map of webs that only changes the edges does not change the space. -/
theorem bijective_onPoints (h : Function.Bijective f.vertex) (A : Type) [CommRing A]
    [Algebra k A] : Function.Bijective ((f.map k).onPoints (A := A)) := by
  refine ⟨fun x y hxy ↦ (W.points A).injective (funext fun b ↦ ?_), surjective_onPoints hv h.1 A⟩
  obtain ⟨a, rfl⟩ := h.2 b
  exact Subtype.ext congr(($hxy a).1)

variable {a₀ : W.Vertex} (h : Function.Injective f.vertex) (ha : Set.range f.vertex = {a₀}ᶜ)
  (h' : Function.Injective f.edge) (hx : Set.range f.edge = {W.right a₀}ᶜ)
  (he : ∀ x p q, W'.edge x p = W'.edge x q → W.edge (f.edge x) p = W.edge (f.edge x) q)
  (h₀ : W.left a₀ ≠ W.right a₀)
  (hb : ∀ p q, W.vertex a₀ p = W.vertex a₀ q → W.edge (W.right a₀) p = W.edge (W.right a₀) q)
include h ha h' hx he h₀ hb

/-- A vertex and the edge on its right can be left out, if the edge has no other end and the same
blocks. -/
theorem isEquivalence_map : (f.map k).IsEquivalence := by
  obtain ⟨x₀, hx₀⟩ : ∃ x, f.edge x = W.left a₀ := hx.ge h₀
  refine fun A _ _ ↦ ⟨fun x y t hxy ↦ ?_, fun y ↦ ?_⟩
  · have hxy' (b : W'.Vertex) : (W'.group A t (W'.left b)).1 * (W.points A x (f.vertex b)).1 *
        (W'.group A t (W'.right b)).1⁻¹ = (W.points A y (f.vertex b)).1 := congr(($hxy b).1)
    let l : blockSubgroup (W.vertex a₀) A := blockSubgroup.inclusion A
      (fun p q hpq ↦ W.vertex_eq_of_left a₀ p q (hx₀ ▸ he x₀ p q hpq)) (W'.group A t x₀)
    let r := (W.points A y a₀)⁻¹ * l * W.points A x a₀
    have key (e : W.Edge) : ∃ z : blockSubgroup (W.edge e) A,
        (∀ e', f.edge e' = e → z.1 = (W'.group A t e').1) ∧ (e = W.right a₀ → z.1 = r.1) := by
      obtain rfl | hne := eq_or_ne e (W.right a₀)
      · exact ⟨blockSubgroup.inclusion A hb r, fun e' he' ↦ (hx.le ⟨e', he'⟩ rfl).elim, fun _ ↦ rfl⟩
      · obtain ⟨e', rfl⟩ : ∃ x, f.edge x = e := hx.ge hne
        exact ⟨blockSubgroup.inclusion A (he e') (W'.group A t e'),
          fun a' ha ↦ by rw [h' ha]; rfl, fun h ↦ (hne h).elim⟩
    choose g hg hg' using key
    refine ⟨(W.group A).symm g, ⟨(W.points A).injective (funext fun a ↦ Subtype.ext ?_),
      (W'.group A).injective (funext fun e ↦ Subtype.ext (hg _ e rfl))⟩, fun g' hg'' ↦ ?_⟩
    · change (g (W.left a)).1 * (W.points A x a).1 * (g (W.right a)).1⁻¹ = _
      obtain rfl | hne := eq_or_ne a a₀
      · rw [hg _ x₀ hx₀, hg' _ rfl]
        have (X Y L : GL (Fin N) A) : L * X * (Y⁻¹ * L * X)⁻¹ = Y := by group
        exact this ..
      · obtain ⟨b, rfl⟩ : ∃ x, f.vertex x = a := ha.ge hne
        rw [hg _ _ (f.left_vertex b).symm, hg _ _ (f.right_vertex b).symm, hxy']
    · have hg₁ (e) : (W.group A g' (f.edge e)).1 = (W'.group A t e).1 := congr(($(hg''.2) e).1)
      refine (W.group A).injective (funext fun e ↦ Subtype.ext ?_)
      obtain rfl | hne := eq_or_ne e (W.right a₀)
      · have h₁ : (W.group A g' (W.left a₀)).1 * (W.points A x a₀).1 *
          (W.group A g' (W.right a₀)).1⁻¹ = (W.points A y a₀).1 := congr(($(hg''.1) a₀).1)
        rw [← hx₀, hg₁, mul_inv_eq_iff_eq_mul, ← inv_mul_eq_iff_eq_mul] at h₁
        exact h₁.symm.trans ((mul_assoc _ _ _).symm.trans (hg' _ rfl).symm)
      · obtain ⟨e, rfl⟩ : ∃ x, f.edge x = e := hx.ge hne
        exact (hg₁ e).trans (hg _ e rfl).symm
  · obtain ⟨x, rfl⟩ := surjective_onPoints (k := k) hv h A y
    exact ⟨x, 1, one_smul _ _⟩

end Vertices

section Split

variable {f} {x : W'.Edge} {p : Fin N} (h : Function.Bijective f.vertex)
  (hv : ∀ a p q,
    W'.vertex a p = W'.vertex a q → W.vertex (f.vertex a) p = W.vertex (f.vertex a) q)
  (h' : Function.Bijective f.edge)
  (he : ∀ y ≠ x, ∀ p q, W'.edge y p = W'.edge y q → W.edge (f.edge y) p = W.edge (f.edge y) q)
  (hp : ∀ q, W.edge (f.edge x) q = W.edge (f.edge x) p → q = p)
  (hx : ∀ q r, q ≠ p → r ≠ p → W'.edge x q = W'.edge x r →
    W.edge (f.edge x) q = W.edge (f.edge x) r)
include h hv h' he hx

/-- If an index is split off from a block of an edge, then the group becomes the group of the
elements that preserve a line and a complement in the vector bundle of the block. -/
theorem isSplitting_map : (W'.blockBundle k x (W'.edge x p)).IsSplitting ⟨p, rfl⟩ (f.map k)
    (W.strandCharacter k (f.edge x) p hp) where
  bijective_onPoints := bijective_onPoints hv h _
  injective_onGroup {A} _ _ g g' hg := by
    refine (W.group A).injective (funext fun e ↦ ?_)
    obtain ⟨e, rfl⟩ := h'.2 e
    exact Subtype.ext congr(($hg e).1)
  mem_range_iff {A} _ _ g := by
    let z (e : W'.Edge) : GL (Fin N) A := (W'.group A g e).1
    constructor
    · rintro ⟨g, rfl⟩ ⟨q, hq⟩ hqp
      have hqp' : W.edge (f.edge x) q ≠ W.edge (f.edge x) p := fun h ↦ hqp (Subtype.ext (hp q h))
      exact ⟨(W.group A g (f.edge x)).2 p q hqp'.symm, (W.group A g (f.edge x)).2 q p hqp'⟩
    · intro hg
      have hz (e : W'.Edge) (q r : Fin N) (hqr : W.edge (f.edge e) q ≠ W.edge (f.edge e) r) :
          (z e).1 q r = 0 := by
        by_cases hqr' : W'.edge e q = W'.edge e r
        · obtain rfl | hne := eq_or_ne e x
          · obtain rfl | hq := eq_or_ne q p
            · exact (hg ⟨r, hqr'.symm⟩ fun h ↦ hqr (congrArg (W.edge _) congr(($h).1).symm)).1
            · obtain rfl | hr := eq_or_ne r p
              · exact (hg ⟨q, hqr'⟩ fun h ↦ hq congr(($h).1)).2
              · exact (hqr (hx q r hq hr hqr')).elim
          · exact (hqr (he e hne q r hqr')).elim
        · exact (W'.group A g e).2 q r hqr'
      have key (e : W.Edge) : ∃ u : blockSubgroup (W.edge e) A,
          ∀ e', f.edge e' = e → u.1 = z e' := by
        obtain ⟨e, rfl⟩ := h'.2 e
        exact ⟨⟨z e, hz e⟩, fun a ha ↦ by rw [h'.1 ha]⟩
      choose u hu using key
      exact ⟨(W.group A).symm u, (W'.group A).injective (funext fun e ↦ Subtype.ext (hu _ e rfl))⟩
  value_eq g := rfl

end Split

end Hom

end Web

end WebsterWilliamson
