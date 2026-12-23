import Canon.Lemmas.LanglandsSatake.Exact.SectionSquare
import Canon.Lemmas.LanglandsStatement.LatticeAmbientSmooth
import Canon.Lemmas.LanglandsStatement.Satake.AmbientInclusion
import Canon.Lemmas.LanglandsStatement.Satake.LoopPointCharts
import Mathlib.CategoryTheory.Limits.Constructions.Over.Products

/-!
# Parts of a matrix realisation

Some of the representations of a matrix realisation may form one themselves. The projection of the
ambient varieties forgets the lattices in the other representations. It commutes with the
inclusions of the levels, the actions of the jets and the points of loops, in cartesian squares. Two
realisations are the two parts of one, whose ambient is the product of theirs.

## Main definitions

* `LanglandsStatement.MatrixRealisation.part`
* `LanglandsStatement.MatrixRealisation.partProjection`

## Main results

* `LanglandsStatement.MatrixRealisation.isPullback_partProjection_family`: the cartesian squares.
* `LanglandsStatement.MatrixRealisation.smooth_partProjection`
* `LanglandsStatement.MatrixRealisation.exists_parts`: two realisations are parts of one.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace CategoryTheory.Limits

variable {C : Type*} [Category* C] {α β γ : Type*} (F : γ → C) (ε : α ⊕ β ≃ γ) [HasProduct F]
  [HasProduct (F ∘ ε)] [HasProduct fun a => F (ε (.inl a))] [HasProduct fun b => F (ε (.inr b))]

/-- The product of a family indexed by a disjoint union is the product of the two parts. -/
def isLimitPartsFan :
    IsLimit (BinaryFan.mk
      (Pi.lift fun a => Pi.π F (ε (.inl a)) : ∏ᶜ F ⟶ ∏ᶜ fun a => F (ε (.inl a)))
      (Pi.lift fun b => Pi.π F (ε (.inr b)) : ∏ᶜ F ⟶ ∏ᶜ fun b => F (ε (.inr b)))) :=
  BinaryFan.isLimitMk
    (fun s => (Pi.lift fun t : α ⊕ β => (Sum.rec (fun i => s.fst ≫ Pi.π (fun a => F (ε (.inl a))) i)
      (fun i => s.snd ≫ Pi.π (fun b => F (ε (.inr b))) i) t : s.pt ⟶ F (ε t)) :
        s.pt ⟶ ∏ᶜ (F ∘ ε)) ≫ (Pi.reindex ε F).hom)
    (fun s => Pi.hom_ext _ _ fun i => by simp)
    (fun s => Pi.hom_ext _ _ fun i => by simp)
    fun s t h h' => Pi.hom_ext _ _ fun j => by
      obtain ⟨a | b, rfl⟩ := ε.surjective j
      · simp [← h]
      · simp [← h']

end CategoryTheory.Limits

namespace LanglandsStatement.MatrixRealisation

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

/-- The representations with given indices generate the functions on the group. -/
def Generates (τ : MatrixRealisation k H) {m : ℕ} (e : Fin m → Fin τ.count) : Prop :=
  Algebra.adjoin k (⋃ j, ⋃ a, ⋃ b,
    ({τ.coeff (e j) a b, HopfAlgebra.antipode k (τ.coeff (e j) a b)} : Set H)) = ⊤

section Part

variable {τ : MatrixRealisation k H} {m : ℕ} {e : Fin m → Fin τ.count} (he : τ.Generates e)

/-- The part of a realisation given by some of its representations. -/
abbrev part : MatrixRealisation k H where
  count := m
  size j := τ.size (e j)
  coeff j := τ.coeff (e j)
  isComatrix j := τ.isComatrix (e j)
  generates := he

variable (N : ℕ) (K : Type u) [CommRing K]

/-- The projection of the ambient to that of a part of the realisation. -/
def partProjection : τ.latticeAmbient N K ⟶ (part he).latticeAmbient N K :=
  Pi.lift fun j => Pi.π (fun j => latticeFactor K (τ.Slots j N)) (e j)

theorem partProjection_factor (j : Fin m) :
    (partProjection he N K).left ≫ (part he).ambientFactor N K j = τ.ambientFactor N K (e j) :=
  congrArg Over.Hom.left (Pi.lift_π _ j)

/-- The projection takes the point of a loop to its point. -/
theorem loopPoint_partProjection (g : LoopGroup k H k) :
    τ.loopPoint N g ≫ partProjection he N k = (part he).loopPoint N g := by
  refine Over.OverMorphism.ext ((part he).ambient_hom_ext N ((Over.w _).trans (Over.w _).symm)
    fun j => (Category.assoc _ _ _).trans ?_)
  refine (congrArg ((τ.loopPoint N g).left ≫ ·) (partProjection_factor he N k j)).trans ?_
  exact (τ.loopPoint_left_factor (N := N) g (e j)).trans
    ((part he).loopPoint_left_factor (N := N) g j).symm

/-- The projections commute with the inclusions of the levels. -/
theorem ambientInclusion_partProjection :
    τ.ambientInclusion N K ≫ partProjection he (N + 1) K =
      partProjection he N K ≫ (part he).ambientInclusion N K := by
  refine Over.OverMorphism.ext ((part he).ambient_hom_ext (N + 1)
    ((Over.w _).trans (Over.w _).symm) fun j => ?_)
  have h₁ := partProjection_factor he (N + 1) K j
  have h₂ := partProjection_factor he N K j
  have h₃ := τ.ambientInclusion_factor N K (e j)
  have h₄ := (part he).ambientInclusion_factor N K j
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₁).trans (h₃.trans ?_))
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine Eq.trans ?_ (congrArg ((partProjection he N K).left ≫ ·) h₄.symm)
  exact (congrArg (· ≫ _) h₂.symm).trans (Category.assoc _ _ _)

/-- The projections commute with the maps of ambients given by matrices. -/
theorem ambientMap_partProjection {K' : Type u} [CommRing K'] (φ : K →+* K')
    (C : ∀ j : Fin τ.count, Matrix (τ.Slots j N) (τ.Slots j N) K') (hC : ∀ j, ∃ D, C j * D = 1) :
    τ.ambientMap N φ C hC ≫ (partProjection he N K).left =
      (partProjection he N K').left ≫
        (part he).ambientMap N φ (fun j => C (e j)) fun j => hC (e j) := by
  refine (part he).ambient_hom_ext N ?_ fun j => ?_
  · rw [Category.assoc, Category.assoc, ambientMap_hom, Over.w, ambientMap_hom, ← Category.assoc,
      Over.w]
  · rw [Category.assoc, Category.assoc, partProjection_factor, ambientMap_factor,
      (part he).ambientMap_factor, ← Category.assoc, partProjection_factor]

/-- **The squares of the projections** with the maps that matrices over an algebra give, for example
the action of the jets, are cartesian. -/
theorem isPullback_partProjection_family (K : Type u) [CommRing K] [Algebra k K]
    (C : ∀ j : Fin τ.count, Matrix (τ.Slots j N) (τ.Slots j N) K) (hC : ∀ j, ∃ D, C j * D = 1) :
    IsPullback (τ.ambientMap N (algebraMap k K) C hC) (partProjection he N K).left
      (partProjection he N k).left
      ((part he).ambientMap N (algebraMap k K) (fun j => C (e j)) fun j => hC (e j)) := by
  refine IsPullback.of_bot ?_ (ambientMap_partProjection he N k (algebraMap k K) C hC)
    (LanglandsSatake.isPullback_familyMap (part he) N (Algebra.ofId k K) _ _)
  rw [Over.w, Over.w]
  exact LanglandsSatake.isPullback_familyMap τ N (Algebra.ofId k K) C hC

end Part

section Sum

variable {τ : MatrixRealisation k H} {m n : ℕ} {ε : Fin m ⊕ Fin n ≃ Fin τ.count}
  (h₁ : τ.Generates (ε ∘ Sum.inl)) (h₂ : τ.Generates (ε ∘ Sum.inr)) (N : ℕ) (K : Type u)
  [CommRing K]

/-- The ambient is the product of those of two complementary parts. -/
theorem isPullback_partProjection :
    IsPullback (partProjection h₁ N K).left (partProjection h₂ N K).left
      ((part h₁).latticeAmbient N K).hom ((part h₂).latticeAmbient N K).hom := by
  exact Over.isPullback_of_binaryFan_isLimit
    (BinaryFan.mk (partProjection h₁ N K) (partProjection h₂ N K))
    (isLimitPartsFan (fun j => latticeFactor K (τ.Slots j N)) ε)

include h₂

/-- The projection to a part with a complementary one is smooth. -/
theorem smooth_partProjection : Smooth (partProjection h₁ N k).left := by
  have := (part h₂).smooth_latticeAmbient N k
  exact MorphismProperty.of_isPullback (P := @Smooth) (isPullback_partProjection h₁ h₂ N k).flip ‹_›

/-- The projection to a part with a complementary one is proper. -/
theorem isProper_partProjection : IsProper (partProjection h₁ N k).left := by
  have := (part h₂).isProper_latticeAmbient N k
  exact MorphismProperty.of_isPullback (P := @IsProper) (isPullback_partProjection h₁ h₂ N k).flip
    ‹_›

end Sum

variable (k H) in
/-- The matrix representations. -/
private abbrev Representation :=
  Σ n, {c : Fin n → Fin n → H // FDComod.IsComatrix (k := k) c}

/-- The coefficients of a matrix representation and their antipodes. -/
private def coefficients (x : Representation k H) : Set H :=
  ⋃ a, ⋃ b, {x.2.1 a b, HopfAlgebra.antipode k (x.2.1 a b)}

/-- A realisation from a family of matrix representations. -/
private abbrev ofFamily {m : ℕ} (f : Fin m → Representation k H)
    (hf : Algebra.adjoin k (⋃ j, coefficients (f j)) = ⊤) : MatrixRealisation k H where
  count := m
  size j := (f j).1
  coeff j := (f j).2.1
  isComatrix j := (f j).2.2
  generates := hf

/-- **Two realisations are complementary parts of one.** -/
theorem exists_parts (ρ σ : MatrixRealisation k H) :
    ∃ (τ : MatrixRealisation k H) (m n : ℕ) (ε : Fin m ⊕ Fin n ≃ Fin τ.count)
      (h₁ : τ.Generates (ε ∘ Sum.inl)) (h₂ : τ.Generates (ε ∘ Sum.inr)),
      part h₁ = ρ ∧ part h₂ = σ := by
  let f (ρ : MatrixRealisation k H) (j : Fin ρ.count) : Representation k H :=
    ⟨ρ.size j, ρ.coeff j, ρ.isComatrix j⟩
  let g := Fin.append (f ρ) (f σ)
  let ε : Fin ρ.count ⊕ Fin σ.count ≃ Fin (ρ.count + σ.count) := finSumFinEquiv
  have hl : (fun i => g (ε (.inl i))) = f ρ := funext (Fin.append_left _ _)
  have hr : (fun i => g (ε (.inr i))) = f σ := funext (Fin.append_right _ _)
  have hgen {m : ℕ} {f f' : Fin m → Representation k H} (h : f = f')
      (hf : Algebra.adjoin k (⋃ j, coefficients (f' j)) = ⊤) :
      Algebra.adjoin k (⋃ j, coefficients (f j)) = ⊤ := h ▸ hf
  have hpart {m : ℕ} {f f' : Fin m → Representation k H} (h : f = f')
      (hf : Algebra.adjoin k (⋃ j, coefficients (f' j)) = ⊤) :
      ofFamily f (hgen h hf) = ofFamily f' hf := by
    subst h
    rfl
  have h₁ := hgen hl ρ.generates
  have h₂ := hgen hr σ.generates
  have h : Algebra.adjoin k (⋃ j, coefficients (g j)) = ⊤ := top_le_iff.1 <| h₁.ge.trans <|
    Algebra.adjoin_mono <|
      Set.iUnion_subset fun i => Set.subset_iUnion (fun j => coefficients (g j)) _
  exact ⟨ofFamily g h, _, _, ε, h₁, h₂, hpart hl ρ.generates, hpart hr σ.generates⟩

end LanglandsStatement.MatrixRealisation

end
