import Canon.Other.Proofs.HigherCategory.SegalSpace.Adjoint

/-!
# Elementary adjoint pairs

Strictly inverse 1-morphisms are adjoint, in particular identities are; a multi-simplicial space
all of whose vertices are degeneracies of objects has adjoints; maps commute with faces.
-/

open CategoryTheory Opposite Simplicial

universe u

namespace Canon

namespace MultiSimplicialSpace

variable {n : ℕ}

lemma map_degenerate_self {X : MultiSimplicialSpace.{u} n} (x : X.Object) {k k' : MultiSimplex n}
    (g : k' ⟶ k) : (X.map g.op).app _ (degenerate x k) = degenerate x k' := by
  change (X.map _ ≫ X.map _).app _ x = (X.map _).app _ x
  rw [← Functor.map_comp]
  rfl

lemma degenerate_zero {X : MultiSimplicialSpace.{u} n} (x : X.Object) :
    degenerate x (MultiSimplex.zero n) = x := by
  have h : MultiSimplex.toZero (MultiSimplex.zero n) = 𝟙 _ :=
    funext fun i ↦ Subsingleton.elim (α := (⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌) _ _
  change (X.map _).app _ x = x
  rw [h, op_id, X.map_id]
  rfl

lemma degenerate_injective {X : MultiSimplicialSpace.{u} n} (k : MultiSimplex n) :
    Function.Injective fun x : X.Object ↦ degenerate x k := fun x y h ↦ by
  have := congrArg ((X.map (Quiver.Hom.op (X := MultiSimplex.zero n) (Y := k)
    fun i ↦ SimplexCategory.const ⦋0⦌ (k i) 0)).app (op ⦋0⦌)) h
  rwa [map_degenerate_self, map_degenerate_self, degenerate_zero, degenerate_zero] at this

/-- The faces of a degenerate simplex are degenerate. -/
lemma face_degenerate {X : MultiSimplicialSpace.{u} (n + 1)} (x : X.Object) {a : ℕ}
    (i : Fin (a + 2)) :
    face i (degenerate x ((MultiSimplex.cons n).obj (⦋a + 1⦌, MultiSimplex.zero n))) =
      degenerate x ((MultiSimplex.cons n).obj (⦋a⦌, MultiSimplex.zero n)) :=
  map_degenerate_self x _

/-- The degeneracies of a degenerate simplex are degenerate. -/
lemma degeneracy_degenerate {X : MultiSimplicialSpace.{u} (n + 1)} (x : X.Object) {a : ℕ}
    (i : Fin (a + 1)) :
    degeneracy i (degenerate x ((MultiSimplex.cons n).obj (⦋a⦌, MultiSimplex.zero n))) =
      degenerate x ((MultiSimplex.cons n).obj (⦋a + 1⦌, MultiSimplex.zero n)) :=
  map_degenerate_self x _

/-- Maps commute with faces. -/
lemma face_map {X Y : MultiSimplicialSpace.{u} (n + 1)} (R : X ⟶ Y) {a : ℕ} (i : Fin (a + 2))
    (σ : X.Simplices (a + 1)) :
    face i (Object.map (sliceMap R _) σ) = Object.map (sliceMap R _) (face i σ) :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (R.naturality _) _) σ).symm

/-- `1`-morphisms which are strictly inverse to each other are adjoint. -/
theorem isAdjointPair_of_inverse {X : MultiSimplicialSpace.{u} (n + 2)} {x y : X.Object}
    (f : (Hom x y).Object) (g : (Hom y x).Object) (β α T T' : _)
    (hβ : IsComposite f g (identity x) β) (hα : IsComposite g f (identity y) α)
    (h₃ : face 3 T = β) (h₀ : face 0 T = α) (h₁ : face 1 T = degeneracy 0 f.1)
    (h₂ : face 2 T = degeneracy 1 f.1)
    (h₃' : face 3 T' = α) (h₀' : face 0 T' = β) (h₁' : face 1 T' = degeneracy 0 g.1)
    (h₂' : face 2 T' = degeneracy 1 g.1)
    (hf₀ : face 2 (degeneracy 0 f.1) = (identity x).1)
    (hf : face 0 (degeneracy 0 f.1) = f.1 ∧ face 1 (degeneracy 0 f.1) = f.1 ∧
      face 2 (degeneracy 1 f.1) = f.1 ∧ face 1 (degeneracy 1 f.1) = f.1)
    (hf₁ : face 0 (degeneracy 1 f.1) = (identity y).1)
    (hg₀ : face 2 (degeneracy 0 g.1) = (identity y).1)
    (hg : face 0 (degeneracy 0 g.1) = g.1 ∧ face 1 (degeneracy 0 g.1) = g.1 ∧
      face 2 (degeneracy 1 g.1) = g.1 ∧ face 1 (degeneracy 1 g.1) = g.1)
    (hg₁ : face 0 (degeneracy 1 g.1) = (identity x).1) :
    IsAdjointPair f g := by
  have hhom : ∀ {a b : X.Object} (k : (Hom a b).Object),
      ((homι a b).app _).app _ (identity k).1 = identityCell k := fun k ↦
    map_degenerate (homι _ _) k _
  have hdeg : ∀ {a : ℕ} (i : Fin (a + 2)) (σ : X.Simplices (a + 1)),
      horizontalFace i (degenerate σ ((MultiSimplex.cons n).obj (⦋1⦌, MultiSimplex.zero n))) =
        degenerate (face i σ) ((MultiSimplex.cons n).obj (⦋1⦌, MultiSimplex.zero n)) := fun i σ ↦
    map_degenerate (X.slice.map (SimplexCategory.δ i).op) σ _
  have hcomp : ∀ {a b : X.Object} (k : (Hom a b).Object) (s t : X.Simplices 2),
      face 1 s = k.1 → face 1 t = k.1 →
      ComposesToIdentity k (horizontalFace 1 (degenerate s _))
        (horizontalFace 1 (degenerate t _)) :=
    fun k s t hs ht ↦ by
    refine ⟨degenerate k.1 _, identity k, ?_, ?_, ?_, rfl⟩
    · exact (map_degenerate_self _ _).trans
        ((congrArg (degenerate · _) hs.symm).trans (hdeg 1 s).symm)
    · exact (map_degenerate_self _ _).trans
        ((congrArg (degenerate · _) ht.symm).trans (hdeg 1 t).symm)
    · exact (map_degenerate_self _ _).trans (hhom k).symm
  refine ⟨identity x, identity y, β, α, identity (identity x), identity (identity y), hβ, hα,
    ⟨T, degenerate (degeneracy 0 f.1) _, degenerate (degeneracy 1 f.1) _, h₃, h₀,
      ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, hcomp f _ _ hf.2.1 hf.2.2.2⟩,
    ⟨T', degenerate (degeneracy 1 g.1) _, degenerate (degeneracy 0 g.1) _, h₃', h₀',
      ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, hcomp g _ _ hg.2.2.2 hg.2.1⟩⟩
  · exact (hdeg _ _).trans ((congrArg (degenerate · _) hf₀).trans (hhom _).symm)
  · exact (hdeg _ _).trans (congrArg (degenerate · _) hf.1)
  · exact face_degenerate _ _
  · exact (face_degenerate _ _).trans (congrArg (degenerate · _) h₁.symm)
  · exact (hdeg _ _).trans (congrArg (degenerate · _) hf.2.2.1)
  · exact (hdeg _ _).trans ((congrArg (degenerate · _) hf₁).trans (hhom _).symm)
  · exact (face_degenerate _ _).trans (congrArg (degenerate · _) h₂.symm)
  · exact face_degenerate _ _
  · exact (hdeg _ _).trans (congrArg (degenerate · _) hg.2.2.1)
  · exact (hdeg _ _).trans ((congrArg (degenerate · _) hg₁).trans (hhom _).symm)
  · exact face_degenerate _ _
  · exact (face_degenerate _ _).trans (congrArg (degenerate · _) h₂'.symm)
  · exact (hdeg _ _).trans ((congrArg (degenerate · _) hg₀).trans (hhom _).symm)
  · exact (hdeg _ _).trans (congrArg (degenerate · _) hg.1)
  · exact (face_degenerate _ _).trans (congrArg (degenerate · _) h₁'.symm)
  · exact face_degenerate _ _

/-- Identities are adjoint to themselves. -/
theorem isAdjointPair_identity {X : MultiSimplicialSpace.{u} (n + 2)} (x : X.Object) :
    IsAdjointPair (identity x) (identity x) := by
  have hs : ∀ i : Fin 2, degeneracy i (identity x).1 = degenerate x _ :=
    degeneracy_degenerate x
  have hf : ∀ (i : Fin 3) (j : Fin 2),
      face i (degeneracy j (identity x).1) = (identity x).1 := fun i j ↦ by
    rw [hs]; exact face_degenerate x i
  exact isAdjointPair_of_inverse (identity x) (identity x)
    (degenerate x _) (degenerate x _) (degenerate x _) (degenerate x _)
    ⟨face_degenerate x 2, face_degenerate x 0, face_degenerate x 1⟩
    ⟨face_degenerate x 2, face_degenerate x 0, face_degenerate x 1⟩
    (face_degenerate x 3) (face_degenerate x 0)
    ((face_degenerate x 1).trans (hs 0).symm) ((face_degenerate x 2).trans (hs 1).symm)
    (face_degenerate x 3) (face_degenerate x 0)
    ((face_degenerate x 1).trans (hs 0).symm) ((face_degenerate x 2).trans (hs 1).symm)
    (hf 2 0) ⟨hf 0 0, hf 1 0, hf 2 1, hf 1 1⟩ (hf 0 1)
    (hf 2 0) ⟨hf 0 0, hf 1 0, hf 2 1, hf 1 1⟩ (hf 0 1)

/-- A multi-simplicial space all of whose vertices are degeneracies of objects has adjoints. -/
theorem hasAdjoints_of_surjective_degenerate : ∀ {n : ℕ} (X : MultiSimplicialSpace.{u} n),
    (∀ k, Function.Surjective fun x : X.Object ↦ degenerate x k) → HasAdjoints X
  | 0, _, _ => trivial
  | 1, _, _ => trivial
  | m + 2, X, hX => by
    have key : ∀ {a b z : X.Object} (k : MultiSimplex (m + 1))
        (σ : (((Hom a b).obj (op k)) : SSet.{u}) _⦋0⦌),
        degenerate z ((MultiSimplex.cons (m + 1)).obj (⦋1⦌, k)) = σ.1 → z = a ∧ z = b := by
      intro a b z k σ hz
      have h := σ.2
      rw [← hz] at h
      have hs : ∀ θ : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌,
          ((X.slice.map θ.op).app (op k)).app _
              (degenerate z ((MultiSimplex.cons (m + 1)).obj (⦋1⦌, k))) = objectSimplex z k :=
        fun θ ↦ map_degenerate_self z _
      have mem : ∀ {S : SSet.{u}} (p q : S _⦋0⦌),
          q ∈ (SSet.Subcomplex.ofSimplex p).obj (op ⦋0⦌) → q = p := fun p q hq ↦ by
        obtain ⟨f, hf⟩ := (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).1 hq
        rw [← hf, Subsingleton.elim f (𝟙 _)]
        simp
      exact ⟨degenerate_injective _ ((hs _).symm.trans (mem _ _ h.1)),
        degenerate_injective _ ((hs _).symm.trans (mem _ _ h.2))⟩
    refine ⟨fun x y f ↦ ?_, fun x y ↦ hasAdjoints_of_surjective_degenerate _ fun k σ ↦ ?_⟩
    · obtain ⟨z, hz⟩ := hX _ f.1
      obtain ⟨rfl, rfl⟩ := key _ f hz
      have hf : f = identity z := Subtype.ext hz.symm
      subst hf
      exact ⟨⟨_, isAdjointPair_identity z⟩, ⟨_, isAdjointPair_identity z⟩⟩
    · obtain ⟨z, hz⟩ := hX _ σ.1
      obtain ⟨rfl, rfl⟩ := key k σ hz
      refine ⟨identity z, Subtype.ext ?_⟩
      refine ((map_degenerate (homι z z) (identity z) k).trans ?_).trans hz
      exact map_degenerate_self z _

/-- If the vertices of the target see no difference between the ends of a 2-morphism, a map
takes an adjoint pair to a composite equal to an identity. -/
theorem exists_composite_of_isAdjointPair {X Y : MultiSimplicialSpace.{u} (n + 2)} (R : X ⟶ Y)
    (hY : ∀ U : Simplices (Y.slice.obj (op ⦋1⦌)) 1, face 1 U = face 0 U) {x y : X.Object}
    {f : (Hom x y).Object} {g : (Hom y x).Object} (h : IsAdjointPair f g) :
    ∃ σ : Y.Simplices 2, face 2 σ = Object.map (sliceMap R _) f.1 ∧
      face 0 σ = Object.map (sliceMap R _) g.1 ∧
      face 1 σ = Object.map (sliceMap R _) (identity x).1 := by
  obtain ⟨b, a, β, α, u, v, ⟨h₂, h₀, h₁⟩, -⟩ := h
  refine ⟨Object.map (sliceMap R _) β, (face_map R 2 β).trans (congrArg _ h₂),
    (face_map R 0 β).trans (congrArg _ h₀), (face_map R 1 β).trans ((congrArg _ h₁).trans ?_)⟩
  let K : Hom x x ⟶ Y.slice.obj (op ⦋1⦌) := homι x x ≫ sliceMap R _
  have mem : ∀ {S : SSet.{u}} (p q : S _⦋0⦌),
      q ∈ (SSet.Subcomplex.ofSimplex p).obj (op ⦋0⦌) → q = p := fun p q hq ↦ by
    obtain ⟨φ, hφ⟩ := (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).1 hq
    rw [← hφ, Subsingleton.elim φ (𝟙 _)]
    simp
  have e₁ : Object.map (sliceMap K _) (face 1 u.1) = Object.map (sliceMap K _) (face 0 u.1) :=
    (face_map K 1 u.1).symm.trans ((hY _).trans (face_map K 0 u.1))
  have hs : face 1 u.1 = objectSimplex (identity x) (MultiSimplex.zero n) := mem _ _ u.2.1
  have ht : face 0 u.1 = objectSimplex b (MultiSimplex.zero n) := mem _ _ u.2.2
  rw [hs, ht] at e₁
  exact (degenerate_injective _ ((map_degenerate K _ _).symm.trans
    (e₁.trans (map_degenerate K _ _)))).symm

end MultiSimplicialSpace

end Canon
