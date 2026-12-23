import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.RowOperations
import Canon.Other.Proofs.LinkHomology.KhovanovRozansky.TangleComplex

/-!
# Isomorphisms between the complexes of two markings of one diagram

Maps of the Koszul parts of all resolutions that are homotopy equivalences and commute with the
maps at the crossings give an isomorphism of the complexes, provided the markless circles
correspond.
-/

noncomputable section

open CategoryTheory

namespace Canon.LinkHomology.KhovanovRozansky

open GradedFreeModule MatrixFactorization

namespace MatrixFactorization

variable {σ : Type} {n : ℕ} {w : MvPolynomial σ ℚ}

/-- A map of factorizations is a homotopy equivalence if it has an inverse up to homotopy. -/
def IsHomotopyEquiv {M N : MatrixFactorization n w} (f : M ⟶ N) : Prop :=
  ∃ g : N ⟶ M, homotopic n w (f ≫ g) (𝟙 M) ∧ homotopic n w (g ≫ f) (𝟙 N)

lemma IsHomotopyEquiv.comp {M N P : MatrixFactorization n w} {f : M ⟶ N} {g : N ⟶ P}
    (hf : IsHomotopyEquiv f) (hg : IsHomotopyEquiv g) : IsHomotopyEquiv (f ≫ g) := by
  obtain ⟨f', hf₁, hf₂⟩ := hf
  obtain ⟨g', hg₁, hg₂⟩ := hg
  refine ⟨g' ≫ f', ?_, ?_⟩
  · have h : homotopic n w (f ≫ (g ≫ g') ≫ f') (f ≫ 𝟙 N ≫ f') :=
      homotopic_comp_left n w f (homotopic_comp_right n w f' hg₁)
    rw [Category.id_comp] at h
    simpa only [Category.assoc] using (homotopic_equivalence n w _ _).trans h hf₁
  · have h : homotopic n w (g' ≫ (f' ≫ f) ≫ g) (g' ≫ 𝟙 N ≫ g) :=
      homotopic_comp_left n w g' (homotopic_comp_right n w g hf₂)
    rw [Category.id_comp] at h
    simpa only [Category.assoc] using (homotopic_equivalence n w _ _).trans h hg₂

/-- A map of factorizations between shifts by equal amounts. -/
def shiftHom {M N : MatrixFactorization n w} (f : M ⟶ N) {p p' : ZMod 2} {q q' : ℤ}
    (hp : p = p') (hq : q = q') : M.shift p q ⟶ N.shift p' q' :=
  ⟨f.1, by subst hp hq; exact isHomogeneousMap_shift f.2.1 p q,
    by subst hp hq; exact shift_comp f.2.2 p q⟩

lemma homotopic_shiftHom {M N : MatrixFactorization n w} {f g : M ⟶ N}
    (h : homotopic n w f g) {p p' : ZMod 2} {q q' : ℤ} (hp : p = p') (hq : q = q') :
    homotopic n w (shiftHom f hp hq) (shiftHom g hp hq) := by
  subst hp hq
  exact isNullHomotopic_shift h p q

variable {α : Type} [Fintype α]

/-- A map into a finite sum is null-homotopic if its components are. -/
lemma isNullHomotopic_of_components {X : MatrixFactorization n w}
    {M : α → MatrixFactorization n w} {f : X ⟶ pi M}
    (h : ∀ i, IsNullHomotopic (f ≫ piProj M i)) : IsNullHomotopic f := by
  choose k hk he using h
  exact ⟨LinearMap.pi k, fun a ⟨i, c⟩ m hm => hk i a c m hm,
    LinearMap.ext fun v => funext fun i => LinearMap.congr_fun (he i) v⟩

/-- Maps into a finite sum are homotopic if their components are. -/
lemma homotopic_of_components {X : MatrixFactorization n w}
    {M : α → MatrixFactorization n w} {f g : X ⟶ pi M}
    (h : ∀ i, homotopic n w (f ≫ piProj M i) (g ≫ piProj M i)) : homotopic n w f g :=
  isNullHomotopic_of_components fun i => by
    rw [Preadditive.sub_comp]
    exact h i

/-- An isomorphism up to homotopy from a pair of maps inverse up to homotopy. -/
def homotopyIso {M N : MatrixFactorization n w} (f : M ⟶ N) (g : N ⟶ M)
    (h₁ : homotopic n w (f ≫ g) (𝟙 M)) (h₂ : homotopic n w (g ≫ f) (𝟙 N)) :
    (CategoryTheory.Quotient.functor (homotopic n w)).obj M ≅
      (CategoryTheory.Quotient.functor _).obj N where
  hom := (CategoryTheory.Quotient.functor _).map f
  inv := (CategoryTheory.Quotient.functor _).map g
  hom_inv_id := by
    rw [← Functor.map_comp, ← CategoryTheory.Functor.map_id]
    exact CategoryTheory.Quotient.sound _ h₁
  inv_hom_id := by
    rw [← Functor.map_comp, ← CategoryTheory.Functor.map_id]
    exact CategoryTheory.Quotient.sound _ h₂

end MatrixFactorization

namespace Marking

variable {b : ℕ} {D : VirtualTangleDiagram b} {μ μ' : Marking D} {n : ℕ} {ε : Fin b → Bool}
  {hε : D.isInward = ε}

lemma circleDegree_arrowCongr (ψ : μ.MarklessCircle ≃ μ'.MarklessCircle)
    (e : μ'.CircleBasis n) :
    μ.circleDegree n (fun f => e (ψ f)) = μ'.circleDegree n e :=
  ψ.sum_comp fun f => (2 * ((e f : ℕ) : ℤ) + 1 - n)

/-- Maps of the terms that are homotopy equivalences and commute with the differentials give an
isomorphism of the complexes of two markings. -/
theorem nonempty_tangleComplex_iso_of_chains (P : ∀ i, μ.chains n hε i ⟶ μ'.chains n hε i)
    (hP : ∀ i, P i ≫ μ'.cubeDifferential n hε i = μ.cubeDifferential n hε i ≫ P (i + 1))
    (hequiv : ∀ i, IsHomotopyEquiv (P i)) :
    Nonempty (μ.tangleComplex n hε ≅ μ'.tangleComplex n hε) := by
  choose P' h₁ h₂ using hequiv
  refine ⟨(HomotopyCategory.quotient _ _).mapIso (HomologicalComplex.Hom.isoOfComponents
    (fun i => ObjectProperty.isoMk _ (homotopyIso (P i) (P' i) (h₁ i) (h₂ i))) ?_)⟩
  rintro i j (rfl : i + 1 = j)
  simp only [cubeComplex, CochainComplex.of_d]
  apply ObjectProperty.hom_ext
  exact ((CategoryTheory.Quotient.functor _).map_comp _ _).symm.trans
    ((congrArg (CategoryTheory.Quotient.functor _).map (hP i)).trans
      ((CategoryTheory.Quotient.functor _).map_comp _ _))

variable (φ : ∀ s, μ.koszulPart n hε s ⟶ μ'.koszulPart n hε s)
  (ψ : μ.MarklessCircle ≃ μ'.MarklessCircle)

/-- The map of chains in degree `i` from maps of the Koszul parts. -/
def chainsHom (i : ℤ) : μ.chains n hε i ⟶ μ'.chains n hε i :=
  piLift _ fun y =>
    piProj (μ.summand n hε i) (y.1, fun f => y.2 (ψ f)) ≫
      shiftHom (φ y.1.1) (by rw [Fintype.card_congr ψ])
        (by rw [circleDegree_arrowCongr ψ y.2])

variable (hφ : ∀ s c (v : Finset (Fin μ.numRows) → μ.Ring), EndsAt D s c →
  (φ s).1 (μ.neighbourMap n s c v) =
    μ'.neighbourMap n s c ((φ (symmDiff s {c})).1 v))

include hφ in
lemma chainsHom_comm (i : ℤ) :
    chainsHom φ ψ i ≫ μ'.cubeDifferential n hε i =
      μ.cubeDifferential n hε i ≫ chainsHom φ ψ (i + 1) := by
  refine MatrixFactorization.hom_ext (LinearMap.ext fun v => funext fun y => ?_)
  show μ'.cubeMap n hε i ((chainsHom φ ψ i).1 v) y =
    (φ y.1.1).1 (μ.cubeMap n hε i v (y.1, fun f => y.2 (ψ f)))
  rw [cubeMap_apply, cubeMap_apply]
  refine Eq.trans (Finset.sum_congr rfl fun c _ => ?_) (map_sum (φ y.1.1).1 _ _).symm
  by_cases h : EndsAt D y.1.1 c
  · rw [dif_pos h, dif_pos h]
    refine Eq.trans ?_ (map_zsmul (φ y.1.1).1 _ _).symm
    exact congrArg (edgeSign D y.1.1 c • ·) (hφ y.1.1 c _ h).symm
  · rw [dif_neg h, dif_neg h]
    exact (map_zero (φ y.1.1).1).symm

lemma homotopic_chainsHom (φ' : ∀ s, μ'.koszulPart n hε s ⟶ μ.koszulPart n hε s)
    (h : ∀ s, homotopic n _ (φ s ≫ φ' s) (𝟙 _)) (i : ℤ) :
    homotopic n _ (chainsHom φ ψ i ≫ chainsHom φ' ψ.symm i) (𝟙 _) := by
  refine homotopic_of_components fun x => ?_
  have he : (fun f => x.2 (ψ.symm (ψ f))) = x.2 := by simp
  have hcomp : (chainsHom φ ψ i ≫ chainsHom φ' ψ.symm i) ≫ piProj _ x =
      piProj (μ.summand n hε i) x ≫ shiftHom (φ x.1.1 ≫ φ' x.1.1) rfl rfl := by
    refine MatrixFactorization.hom_ext (LinearMap.ext fun v => ?_)
    show (φ' x.1.1).1 ((φ x.1.1).1 (v (x.1, fun f => x.2 (ψ.symm (ψ f))))) = _
    rw [he]
    rfl
  have hid : 𝟙 (μ.chains n hε i) ≫ piProj _ x =
      piProj (μ.summand n hε i) x ≫ shiftHom (𝟙 _) rfl rfl :=
    MatrixFactorization.hom_ext (LinearMap.ext fun v => rfl)
  have key := homotopic_comp_left n _ (piProj (μ.summand n hε i) x)
    (homotopic_shiftHom (h x.1.1) (p := (Fintype.card μ.MarklessCircle : ZMod 2))
      (q := quantumShift D n x.1.1 + μ.circleDegree n x.2) rfl rfl)
  exact Eq.mpr (congr (congrArg _ hcomp) hid) key

include ψ in
/-- Homotopy equivalences of the Koszul parts that commute with the maps at the crossings give
an isomorphism of the complexes of two markings. -/
theorem nonempty_tangleComplex_iso_of_koszulPart
    (hφ : ∀ s c (v : Finset (Fin μ.numRows) → μ.Ring), EndsAt D s c →
      (φ s).1 (μ.neighbourMap n s c v) =
        μ'.neighbourMap n s c ((φ (symmDiff s {c})).1 v))
    (hequiv : ∀ s, IsHomotopyEquiv (φ s)) :
    Nonempty (μ.tangleComplex n hε ≅ μ'.tangleComplex n hε) := by
  choose φ' h₁ h₂ using hequiv
  have h₂' : ∀ i, homotopic n _ (chainsHom φ' ψ.symm i ≫ chainsHom φ ψ i) (𝟙 _) := fun i => by
    simpa using homotopic_chainsHom φ' ψ.symm φ h₂ i
  exact nonempty_tangleComplex_iso_of_chains (chainsHom φ ψ) (chainsHom_comm φ ψ hφ) fun i =>
    ⟨chainsHom φ' ψ.symm i, homotopic_chainsHom φ ψ φ' h₁ i, h₂' i⟩

end Marking

end Canon.LinkHomology.KhovanovRozansky
