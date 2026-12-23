import Canon.Lemmas.RingTheory.GradedBimodCat.Basic

/-!
# The shift of graded bimodules

The shifted bimodule `M(n)` of a graded bimodule `M` is the same bimodule with the piece of
degree `d + n` of `M` in degree `d`. Shifting is a functor, the shift by `0` is isomorphic to
the identity and the shift by `n` followed by the shift by `m` to the shift by `n + m`.
-/

open CategoryTheory MulOpposite

namespace GradedBimodCat

universe u

variable {R : Type u} [CommRing R] {σ : Type*} [SetLike σ R] [AddSubgroupClass σ R]
  {𝒜 : ℤ → σ} [GradedRing 𝒜]

/-- An additive bijection between two graded bimodules that commutes with both actions and
matches the pieces of each degree is an isomorphism of graded bimodules. -/
def isoOfAddEquiv {M N : GradedBimodCat 𝒜} (φ : M.carrier ≃+ N.carrier)
    (h₁ : ∀ (r : R) y, φ (r • y) = r • φ y) (h₂ : ∀ (r : R) y, φ (op r • y) = op r • φ y)
    (h₃ : ∀ d y, y ∈ M.piece d ↔ φ y ∈ N.piece d) : M ≅ N where
  hom := ⟨φ.toAddMonoidHom, h₁, h₂, fun d y hy => (h₃ d y).1 hy⟩
  inv := ⟨φ.symm.toAddMonoidHom,
    fun r y => φ.injective (by
      change φ (φ.symm (r • y)) = φ (r • φ.symm y)
      rw [h₁, φ.apply_symm_apply, φ.apply_symm_apply]),
    fun r y => φ.injective (by
      change φ (φ.symm (op r • y)) = φ (op r • φ.symm y)
      rw [h₂, φ.apply_symm_apply, φ.apply_symm_apply]),
    fun d y hy => (h₃ d _).2 (by
      change φ (φ.symm y) ∈ N.piece d
      rwa [φ.apply_symm_apply])⟩
  hom_inv_id := hom_ext fun x => φ.symm_apply_apply x
  inv_hom_id := hom_ext fun x => φ.apply_symm_apply x

/-- The shifted bimodule `M(n)`: the bimodule `M` with its degrees lowered by `n`, so that the
piece of degree `d` of `M(n)` is the piece of degree `d + n` of `M`. -/
def shift (M : GradedBimodCat 𝒜) (n : ℤ) : GradedBimodCat 𝒜 where
  carrier := M.carrier
  piece := GradedBimod.shift M.piece n
  isGrading := M.isGrading.shift n

/-- The piece of degree `d` of `M(n)` is the piece of degree `d + n` of `M`. -/
theorem shift_piece (M : GradedBimodCat 𝒜) (n d : ℤ) : (M.shift n).piece d = M.piece (d + n) :=
  rfl

/-- A morphism of graded bimodules is a morphism between their shifts. -/
def shiftMap {M N : GradedBimodCat 𝒜} (f : M ⟶ N) (n : ℤ) : M.shift n ⟶ N.shift n :=
  ⟨f.1, f.2.1, f.2.2.1, fun j m hm => f.2.2.2 (j + n) m hm⟩

/-- The shift by `n` as a functor. -/
def shiftFunctor (n : ℤ) : GradedBimodCat 𝒜 ⥤ GradedBimodCat 𝒜 where
  obj M := M.shift n
  map f := shiftMap f n

instance (n : ℤ) : (shiftFunctor (𝒜 := 𝒜) n).Faithful :=
  ⟨fun {M N} _ _ h => hom_ext fun x => congrArg (fun t : M.shift n ⟶ N.shift n => t.1 x) h⟩

instance (n : ℤ) : (shiftFunctor (𝒜 := 𝒜) n).Full :=
  ⟨fun {M N} g => ⟨⟨g.1, g.2.1, g.2.2.1, fun j m hm => by
    have h : m ∈ (M.shift n).piece (j - n) := by
      rw [shift_piece, sub_add_cancel]
      exact hm
    have h' : g.1 m ∈ (N.shift n).piece (j - n) := g.2.2.2 (j - n) m h
    rwa [shift_piece, sub_add_cancel] at h'⟩, rfl⟩⟩

/-- The shift by `0` of a graded bimodule is the bimodule itself. -/
def shiftZeroIso (M : GradedBimodCat 𝒜) : M.shift 0 ≅ M :=
  isoOfAddEquiv (AddEquiv.refl M.carrier) (fun _ _ => rfl) (fun _ _ => rfl) fun d y => by
    rw [shift_piece, add_zero]
    rfl

/-- The shift by `n` followed by the shift by `m` is the shift by `n + m`. -/
def shiftShiftIso (M : GradedBimodCat 𝒜) (n m : ℤ) : (M.shift n).shift m ≅ M.shift (n + m) :=
  isoOfAddEquiv (AddEquiv.refl M.carrier) (fun _ _ => rfl) (fun _ _ => rfl) fun d y => by
    rw [shift_piece, shift_piece, shift_piece, add_assoc, add_comm m n]
    rfl

instance (n : ℤ) : (shiftFunctor (𝒜 := 𝒜) n).EssSurj :=
  ⟨fun M => ⟨M.shift (-n), ⟨isoOfAddEquiv (AddEquiv.refl M.carrier) (fun _ _ => rfl)
    (fun _ _ => rfl) fun d y => by
      change y ∈ ((M.shift (-n)).shift n).piece d ↔ y ∈ M.piece d
      rw [shift_piece, shift_piece, add_neg_cancel_right]
      rfl⟩⟩⟩

/-- The group `Hom•(M, N)` of the graded bimodule maps of all degrees is the direct sum of the
groups of the morphisms from `M` to the shifts `N(i)` of `N`. -/
def gradedHomEquiv (M N : GradedBimodCat 𝒜) :
    GradedBimod.GradedHom R M.piece N.piece ≃+ DirectSum ℤ fun i => (M ⟶ N.shift i) :=
  AddEquiv.refl _

/-- The part of degree `i` of an element of `Hom•(M, N)` is its term in `Hom(M, N(i))`. -/
theorem gradedHomEquiv_apply (M N : GradedBimodCat 𝒜)
    (x : GradedBimod.GradedHom R M.piece N.piece) (i : ℤ) :
    (gradedHomEquiv M N x i).1 = x.component i :=
  rfl

/-- The bimodule `R(n)` is the shift by `n` of `R`. -/
theorem shift_ofRing (n : ℤ) : (ofRing 𝒜 0).shift n = ofRing 𝒜 n := by
  have h : GradedBimod.shift (ofRing 𝒜 0).piece n = (ofRing 𝒜 n).piece :=
    funext fun d => congrArg (fun j => AddSubgroup.ofClass (𝒜 j)) (add_zero (d + n))
  unfold shift
  simp only [h]
  rfl

end GradedBimodCat
