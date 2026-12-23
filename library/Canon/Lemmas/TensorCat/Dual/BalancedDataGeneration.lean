/-
Isomorphisms of functors with balancings: the commutation with the balancings is generated
by a few objects of the acting category.
-/
import Canon.Lemmas.TensorCat.Dual.BalancedData

/-!
# Generation of the commutation with balancings

Let `Φ` and `Ψ` be functors of two variables `M × N → L` with balancings over a monoidal
category `X` (`TensorCat.BalancedData`), and `θ : Φ ⟶ Ψ` a natural transformation of the
underlying functors. That `θ` commutes with the balancings at a triple `(m, x, n)`
(`BalancedData.CommAt`) is a condition that

* holds at `(m, x ⊗ x', n)`, `(m ⊙ᵣ x, x', n)` and `(m, x, x' ⊙ₗ n)` as soon as it holds at
  two of these three triples (`CommAt.tensor`, `CommAt.of_tensor_left`,
  `CommAt.of_tensor_right`), by the pentagon;
* is invariant under isomorphisms in each of the three variables (`CommAt.of_iso_left`,
  `CommAt.of_iso_middle`, `CommAt.of_iso_right`).

So it is enough to know it on a small set of triples, and to have isomorphisms between
objects, with no equation between them (`BalancedData.commAt_of_generators`).
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

universe v₁ u₁ v₂ u₂ v₃ u₃ v₄ u₄

namespace BalancedData

variable {X : Type u₁} [Category.{v₁} X] [MonoidalCategory X] {M : Type u₂} [Category.{v₂} M]
  [MonoidalRightAction X M] {N : Type u₃} [Category.{v₃} N] [MonoidalLeftAction X N]
  {L : Type u₄} [Category.{v₄} L]

section Naturality

variable (Φ : BalancedData X M N L)

/-- The balancing is natural in the first variable. -/
@[reassoc]
theorem balancing_naturality_left {m m' : M} (f : m ⟶ m') (x : X) (n : N) :
    (Φ.functor.map (f ⊵ᵣ x)).app n ≫ (Φ.balancing m' x n).hom =
      (Φ.balancing m x n).hom ≫ (Φ.functor.map f).app (x ⊙ₗ n) := by
  have h := Φ.balancing_naturality f (𝟙 x) (𝟙 n)
  simpa using h

/-- The balancing is natural in the object that is moved across. -/
@[reassoc]
theorem balancing_naturality_middle (m : M) {x x' : X} (g : x ⟶ x') (n : N) :
    (Φ.functor.map (m ⊴ᵣ g)).app n ≫ (Φ.balancing m x' n).hom =
      (Φ.balancing m x n).hom ≫ (Φ.functor.obj m).map (g ⊵ₗ n) := by
  have h := Φ.balancing_naturality (𝟙 m) g (𝟙 n)
  simpa using h

/-- The balancing is natural in the second variable. -/
@[reassoc]
theorem balancing_naturality_right (m : M) (x : X) {n n' : N} (h : n ⟶ n') :
    (Φ.functor.obj (m ⊙ᵣ x)).map h ≫ (Φ.balancing m x n').hom =
      (Φ.balancing m x n).hom ≫ (Φ.functor.obj m).map (x ⊴ₗ h) := by
  have h' := Φ.balancing_naturality (𝟙 m) (𝟙 x) h
  simpa using h'

/-- The inverse of the balancing is natural in the object that is moved across. -/
@[reassoc]
theorem balancing_inv_naturality_middle (m : M) {x x' : X} (g : x ⟶ x') (n : N) :
    (Φ.balancing m x n).inv ≫ (Φ.functor.map (m ⊴ᵣ g)).app n =
      (Φ.functor.obj m).map (g ⊵ₗ n) ≫ (Φ.balancing m x' n).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, Φ.balancing_naturality_middle]

/-- The inverse of the balancing is natural in the second variable. -/
@[reassoc]
theorem balancing_inv_naturality_right (m : M) (x : X) {n n' : N} (h : n ⟶ n') :
    (Φ.balancing m x n).inv ≫ (Φ.functor.obj (m ⊙ᵣ x)).map h =
      (Φ.functor.obj m).map (x ⊴ₗ h) ≫ (Φ.balancing m x n').inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, Φ.balancing_naturality_right]

/-- The balancing at a tensor product, through the balancings at the two factors. -/
theorem balancing_tensor_hom (m : M) (x x' : X) (n : N) :
    (Φ.balancing m (x ⊗ x') n).hom =
      (Φ.functor.map (αᵣ m x x').hom).app n ≫ (Φ.balancing (m ⊙ᵣ x) x' n).hom ≫
        (Φ.balancing m x (x' ⊙ₗ n)).hom ≫ (Φ.functor.obj m).map (αₗ x x' n).inv := by
  rw [← cancel_mono ((Φ.functor.obj m).map (αₗ x x' n).hom), ← Φ.pentagon]
  simp only [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
    Category.comp_id]

end Naturality

section CommAt

variable {Φ Ψ : BalancedData X M N L} (θ : Φ.functor ⟶ Ψ.functor)

/-- A natural transformation between the underlying functors of two functors with
balancings commutes with the balancings at the objects `m`, `x` and `n`. -/
def CommAt (m : M) (x : X) (n : N) : Prop :=
  (Φ.balancing m x n).hom ≫ (θ.app m).app (x ⊙ₗ n) =
    (θ.app (m ⊙ᵣ x)).app n ≫ (Ψ.balancing m x n).hom

variable {θ}

/-- The two sides of the commutation at a tensor product, through the balancings at the two
factors. -/
theorem commAt_tensor_iff (m : M) (x x' : X) (n : N) :
    CommAt θ m (x ⊗ x') n ↔
      (Φ.balancing (m ⊙ᵣ x) x' n).hom ≫ (Φ.balancing m x (x' ⊙ₗ n)).hom ≫
          (θ.app m).app (x ⊙ₗ x' ⊙ₗ n) =
        (θ.app ((m ⊙ᵣ x) ⊙ᵣ x')).app n ≫ (Ψ.balancing (m ⊙ᵣ x) x' n).hom ≫
          (Ψ.balancing m x (x' ⊙ₗ n)).hom := by
  unfold CommAt
  rw [Φ.balancing_tensor_hom, Ψ.balancing_tensor_hom]
  have e1 : ((Φ.functor.map (αᵣ m x x').hom).app n ≫ (Φ.balancing (m ⊙ᵣ x) x' n).hom ≫
        (Φ.balancing m x (x' ⊙ₗ n)).hom ≫ (Φ.functor.obj m).map (αₗ x x' n).inv) ≫
          (θ.app m).app ((x ⊗ x') ⊙ₗ n) =
      (Φ.functor.map (αᵣ m x x').hom).app n ≫ ((Φ.balancing (m ⊙ᵣ x) x' n).hom ≫
        (Φ.balancing m x (x' ⊙ₗ n)).hom ≫ (θ.app m).app (x ⊙ₗ x' ⊙ₗ n)) ≫
          (Ψ.functor.obj m).map (αₗ x x' n).inv := by
    simp only [Category.assoc]
    rw [(θ.app m).naturality]
  have e2 : (θ.app (m ⊙ᵣ (x ⊗ x'))).app n ≫ (Ψ.functor.map (αᵣ m x x').hom).app n ≫
        (Ψ.balancing (m ⊙ᵣ x) x' n).hom ≫ (Ψ.balancing m x (x' ⊙ₗ n)).hom ≫
          (Ψ.functor.obj m).map (αₗ x x' n).inv =
      (Φ.functor.map (αᵣ m x x').hom).app n ≫ ((θ.app ((m ⊙ᵣ x) ⊙ᵣ x')).app n ≫
        (Ψ.balancing (m ⊙ᵣ x) x' n).hom ≫ (Ψ.balancing m x (x' ⊙ₗ n)).hom) ≫
          (Ψ.functor.obj m).map (αₗ x x' n).inv := by
    simp only [Category.assoc]
    rw [NatTrans.naturality_app_assoc]
  rw [e1, e2, cancel_epi, cancel_mono]

/-- The commutation at `(m, x ⊗ x', n)` follows from those at `(m, x, x' ⊙ₗ n)` and at
`(m ⊙ᵣ x, x', n)`. -/
theorem CommAt.tensor {m : M} {x x' : X} {n : N} (h₁ : CommAt θ m x (x' ⊙ₗ n))
    (h₂ : CommAt θ (m ⊙ᵣ x) x' n) : CommAt θ m (x ⊗ x') n := by
  rw [commAt_tensor_iff]
  unfold CommAt at h₁ h₂
  rw [h₁, reassoc_of% h₂]

/-- The commutation at `(m, x, x' ⊙ₗ n)` follows from those at `(m, x ⊗ x', n)` and at
`(m ⊙ᵣ x, x', n)`. -/
theorem CommAt.of_tensor_left {m : M} {x x' : X} {n : N} (h : CommAt θ m (x ⊗ x') n)
    (h₂ : CommAt θ (m ⊙ᵣ x) x' n) : CommAt θ m x (x' ⊙ₗ n) := by
  rw [commAt_tensor_iff] at h
  unfold CommAt at h₂ ⊢
  rw [← reassoc_of% h₂] at h
  exact (cancel_epi _).1 h

/-- The commutation at `(m ⊙ᵣ x, x', n)` follows from those at `(m, x ⊗ x', n)` and at
`(m, x, x' ⊙ₗ n)`. -/
theorem CommAt.of_tensor_right {m : M} {x x' : X} {n : N} (h : CommAt θ m (x ⊗ x') n)
    (h₁ : CommAt θ m x (x' ⊙ₗ n)) : CommAt θ (m ⊙ᵣ x) x' n := by
  rw [commAt_tensor_iff] at h
  unfold CommAt at h₁ ⊢
  rw [h₁, ← Category.assoc, ← Category.assoc] at h
  exact (cancel_mono _).1 h

/-- The commutation with the balancings is invariant under isomorphisms of the object that
is moved across. -/
theorem CommAt.of_iso_middle {m : M} {x x' : X} {n : N} (g : x ≅ x') (h : CommAt θ m x n) :
    CommAt θ m x' n := by
  unfold CommAt at h ⊢
  rw [← cancel_epi ((Φ.functor.map (m ⊴ᵣ g.hom)).app n), Φ.balancing_naturality_middle_assoc,
    (θ.app m).naturality, reassoc_of% h, ← Ψ.balancing_naturality_middle,
    NatTrans.naturality_app_assoc]

/-- The commutation with the balancings is invariant under isomorphisms of the first
object. -/
theorem CommAt.of_iso_left {m m' : M} {x : X} {n : N} (f : m ≅ m') (h : CommAt θ m x n) :
    CommAt θ m' x n := by
  unfold CommAt at h ⊢
  rw [← cancel_epi ((Φ.functor.map (f.hom ⊵ᵣ x)).app n), Φ.balancing_naturality_left_assoc,
    NatTrans.naturality_app, reassoc_of% h, ← Ψ.balancing_naturality_left,
    NatTrans.naturality_app_assoc]

/-- The commutation with the balancings is invariant under isomorphisms of the second
object. -/
theorem CommAt.of_iso_right {m : M} {x : X} {n n' : N} (e : n ≅ n') (h : CommAt θ m x n) :
    CommAt θ m x n' := by
  unfold CommAt at h ⊢
  rw [← cancel_epi ((Φ.functor.obj (m ⊙ᵣ x)).map e.hom), Φ.balancing_naturality_right_assoc,
    (θ.app m).naturality, reassoc_of% h, ← Ψ.balancing_naturality_right,
    (θ.app (m ⊙ᵣ x)).naturality_assoc]

end CommAt

section Generation

variable {Φ Ψ : BalancedData X M N L} {θ : Φ.functor ⟶ Ψ.functor}

/-- If every object of `M` is in the orbit of `m₀` under the objects `s w` of `X`, which
are closed under tensor products up to isomorphism, then the commutation with the
balancings at the triples `(m₀, s w, n)` implies it at all triples `(m, s w, n)`. -/
theorem commAt_of_base {m₀ : M} {s : M → X} (hA : ∀ (w : M) (n : N), CommAt θ m₀ (s w) n)
    (hM : ∀ m : M, Nonempty (m₀ ⊙ᵣ s m ≅ m))
    (hs : ∀ m w : M, ∃ m' : M, Nonempty (s m ⊗ s w ≅ s m')) (m w : M) (n : N) :
    CommAt θ m (s w) n := by
  obtain ⟨f⟩ := hM m
  obtain ⟨m', ⟨g⟩⟩ := hs m w
  exact (((hA m' n).of_iso_middle g.symm).of_tensor_right (hA m (s w ⊙ₗ n))).of_iso_left f

/-- The commutation of a natural transformation with the balancings holds at all triples
as soon as it holds at the triples `(m₀, s w, n)` and `(m₀, t n, n₀)`, where every object of
`M` is isomorphic to some `m₀ ⊙ᵣ s m`, every object of `N` to some `t n ⊙ₗ n₀`, and every
object of `X` is a product `s w ⊗ x₂` with `x₂` an object that commutes with the objects
`s m`, preserves the objects `t n` and moves `m₀` to the orbit of `m₀` under the objects
`s w`. Only the existence of the isomorphisms is used. -/
theorem commAt_of_generators {m₀ : M} {n₀ : N} {s : M → X} {t : N → X}
    (hA : ∀ (w : M) (n : N), CommAt θ m₀ (s w) n) (hQ : ∀ n : N, CommAt θ m₀ (t n) n₀)
    (hM : ∀ m : M, Nonempty (m₀ ⊙ᵣ s m ≅ m)) (hN : ∀ n : N, Nonempty (t n ⊙ₗ n₀ ≅ n))
    (hs : ∀ m w : M, ∃ m' : M, Nonempty (s m ⊗ s w ≅ s m'))
    (hX : ∀ x : X, ∃ (w : M) (x₂ : X), Nonempty (s w ⊗ x₂ ≅ x) ∧
      (∃ w' : M, Nonempty (m₀ ⊙ᵣ s w' ≅ m₀ ⊙ᵣ x₂) ∧
        ∀ n : N, ∃ n' : N, Nonempty (t n' ≅ s w' ⊗ t n)) ∧
      (∀ n : N, ∃ n' : N, Nonempty (t n' ≅ x₂ ⊗ t n)) ∧
      ∀ m : M, ∃ m' : M, Nonempty (x₂ ⊗ s m' ≅ s m ⊗ x₂))
    (m : M) (x : X) (n : N) : CommAt θ m x n := by
  have h1 := commAt_of_base hA hM hs
  obtain ⟨w, x₂, ⟨e⟩, ⟨w', ⟨e'⟩, hw'⟩, hx₂, hc⟩ := hX x
  have h2 : ∀ n : N, CommAt θ m₀ x₂ n := by
    intro n
    obtain ⟨en⟩ := hN n
    obtain ⟨n', ⟨g'⟩⟩ := hx₂ n
    obtain ⟨n'', ⟨g''⟩⟩ := hw' n
    have a : CommAt θ (m₀ ⊙ᵣ s w') (t n) n₀ :=
      ((hQ n'').of_iso_middle g'').of_tensor_right (hA w' (t n ⊙ₗ n₀))
    exact (((hQ n').of_iso_middle g').of_tensor_left (a.of_iso_left e')).of_iso_right en
  have h3 : ∀ (m : M) (n : N), CommAt θ m x₂ n := by
    intro m n
    obtain ⟨f⟩ := hM m
    obtain ⟨m', ⟨c⟩⟩ := hc m
    have b : CommAt θ m₀ (x₂ ⊗ s m') n := (h2 (s m' ⊙ₗ n)).tensor (h1 (m₀ ⊙ᵣ x₂) m' n)
    exact ((b.of_iso_middle c).of_tensor_right (hA m (x₂ ⊙ₗ n))).of_iso_left f
  exact ((h1 m w (x₂ ⊙ₗ n)).tensor (h3 (m ⊙ᵣ s w) n)).of_iso_middle e

end Generation

end BalancedData

end TensorCat
