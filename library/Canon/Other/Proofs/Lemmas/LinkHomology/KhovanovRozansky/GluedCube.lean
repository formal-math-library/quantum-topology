import Canon.Other.Proofs.Lemmas.Algebra.Homology.BoundedTotalComplex
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.GluedStates

/-!
# The complex of a glued marking

The complex of a marking glued from two is the total complex of their complexes under gluing: a
vector of a pair of terms goes, at a pair of resolutions, to the glued chains of its parts.
-/

noncomputable section

open CategoryTheory MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky

open MatrixFactorization GradedFreeModule Marking Gluing

namespace Gluing

variable {σ₁ σ₂ ι σ : Type} (f₁ : σ₁ → MvPolynomial ι (MvPolynomial σ ℚ))
  (f₂ : σ₂ → MvPolynomial ι (MvPolynomial σ ℚ))
  {n : ℕ} {w₁ : MvPolynomial σ₁ ℚ} {w₂ : MvPolynomial σ₂ ℚ} {ι₁ ι₂ : Type} {m₁ m₂ : ℕ}
  {x₁ y₁ : Fin m₁ → MvPolynomial ι₁ (MvPolynomial σ₁ ℚ)}
  {x₂ y₂ : Fin m₂ → MvPolynomial ι₂ (MvPolynomial σ₂ ℚ)} {s₁ : Fin m₁ → ℤ} {s₂ : Fin m₂ → ℤ}
  {o₁ o₂ : ℤ} (hw₁ : ∑ r, x₁ r * y₁ r = C w₁) (hx₁ : ∀ r, HasTotalDegree (x₁ r) (n + 1 - s₁ r))
  (hy₁ : ∀ r, HasTotalDegree (y₁ r) (n + 1 + s₁ r)) (hw₂ : ∑ r, x₂ r * y₂ r = C w₂)
  (hx₂ : ∀ r, HasTotalDegree (x₂ r) (n + 1 - s₂ r))
  (hy₂ : ∀ r, HasTotalDegree (y₂ r) (n + 1 + s₂ r))

/-- Maps to shifted Koszul factorizations are glued as maps to their modules. -/
lemma tensorMap_shift_koszul {M : GradedFreeModule σ₁} {M' : GradedFreeModule σ₂} (p p' : ZMod 2)
    (q q' : ℤ) (deg₁ : Finset (Fin m₁) → ℤ) (deg₂ : Finset (Fin m₂) → ℤ)
    (F : M.Carrier →ₗ[MvPolynomial σ₁ ℚ] (koszulModule ι₁ σ₁ deg₁).Carrier)
    (G : M'.Carrier →ₗ[MvPolynomial σ₂ ℚ] (koszulModule ι₂ σ₂ deg₂).Carrier) :
    tensorMap f₁ f₂
        (N := ((koszulFactorization x₁ y₁ s₁ o₁ hw₁ hx₁ hy₁).shift p q).toGradedFreeModule)
        (N' := ((koszulFactorization x₂ y₂ s₂ o₂ hw₂ hx₂ hy₂).shift p' q').toGradedFreeModule)
        F G =
      tensorMap f₁ f₂ F G :=
  rfl

lemma glueHom_apply {ι' : Type} {w : MvPolynomial σ ℚ} (Φ : Data n ι' w₁ w₂ w)
    {M N : MatrixFactorization n w₁} {M' N' : MatrixFactorization n w₂} (f : M ⟶ N) (g : M' ⟶ N')
    (v : M.Index × M'.Index →₀ MvPolynomial ι' (MvPolynomial σ ℚ)) :
    (glueHom Φ f g).1 v = tensorMap Φ.left Φ.right f.1 g.1 v :=
  rfl

end Gluing

namespace Marking

variable {b : ℕ} {D : VirtualTangleDiagram b} (μ : Marking D) (n : ℕ) {ε : Fin b → Bool}
  (hε : D.isInward = ε)

/-- The projection of a term of the cube to a summand. -/
def chainsProj {i : ℤ} (y : μ.Summand n i) : μ.chains n hε i ⟶ μ.summand n hε i y :=
  piProj _ y

/-- The inclusion of a summand into a term of the cube. -/
def chainsIncl {i : ℤ} (y : μ.Summand n i) : μ.summand n hε i y ⟶ μ.chains n hε i :=
  piIncl _ y

/-- The map into a term of the cube with given components. -/
def chainsLift {i : ℤ} {X : MatrixFactorization n (boundaryPotential n ε)}
    (g : ∀ y : μ.Summand n i, X ⟶ μ.summand n hε i y) : X ⟶ μ.chains n hε i :=
  piLift _ g

lemma chainsLift_proj {i : ℤ} {X : MatrixFactorization n (boundaryPotential n ε)}
    (g : ∀ y : μ.Summand n i, X ⟶ μ.summand n hε i y) (y : μ.Summand n i) :
    μ.chainsLift n hε g ≫ μ.chainsProj n hε y = g y :=
  piLift_piProj _ g y

lemma chainsIncl_proj_self {i : ℤ} (y : μ.Summand n i) :
    μ.chainsIncl n hε y ≫ μ.chainsProj n hε y = 𝟙 _ :=
  piIncl_piProj_self _ y

lemma chainsIncl_proj_ne {i : ℤ} {y y' : μ.Summand n i} (h : y ≠ y') :
    μ.chainsIncl n hε y ≫ μ.chainsProj n hε y' = 0 :=
  piIncl_piProj_ne _ h

lemma sum_chainsProj_incl (i : ℤ) :
    ∑ y : μ.Summand n i, μ.chainsProj n hε y ≫ μ.chainsIncl n hε y = 𝟙 _ :=
  sum_piProj_piIncl (μ.summand n hε i)

lemma hom_chains_ext {i : ℤ} {X : MatrixFactorization n (boundaryPotential n ε)}
    {f g : X ⟶ μ.chains n hε i}
    (h : ∀ y, f ≫ μ.chainsProj n hε y = g ≫ μ.chainsProj n hε y) : f = g :=
  hom_pi_ext h

/-- The complex of a marking in all factorizations up to homotopy. -/
def homotopyCube :
    CochainComplex (CategoryTheory.Quotient (homotopic n (boundaryPotential n ε))) ℤ :=
  ((finiteCohomology n (boundaryPotential n ε)).ι.mapHomologicalComplex _).obj
    (μ.cubeComplex n hε)

lemma homotopyCube_d (i : ℤ) :
    (μ.homotopyCube n hε).d i (i + 1) =
      (CategoryTheory.Quotient.functor _).map (μ.cubeDifferential n hε i) := by
  simp only [homotopyCube, Functor.mapHomologicalComplex_obj_d, cubeComplex, CochainComplex.of_d]
  rfl

end Marking

namespace GluedMarking

variable {b₁ b₂ b : ℕ} {D₁ : VirtualTangleDiagram b₁} {D₂ : VirtualTangleDiagram b₂}
  {D : VirtualTangleDiagram b} {ι : Type} {μ₁ : Marking D₁} {μ₂ : Marking D₂} {μ : Marking D}
  (G : GluedMarking ι μ₁ μ₂ μ) (n : ℕ) {ε₁ : Fin b₁ → Bool} {ε₂ : Fin b₂ → Bool}
  {ε : Fin b → Bool} (hε₁ : D₁.isInward = ε₁) (hε₂ : D₂.isInward = ε₂) (hε : D.isInward = ε)

lemma height_leftState_add_rightState (s : Finset (Fin D.numCrossings)) :
    height D₁ (G.leftState s) + height D₂ (G.rightState s) = height D s := by
  conv_rhs => rw [← G.state_leftState_rightState s, G.height_state]

/-- The right part of a summand whose left part has height `i`. -/
lemma height_rightState {i j k : ℤ} (hk : i + j = k) (y : μ.Summand n k)
    (h : height D₁ (G.leftState y.1.1) = i) : height D₂ (G.rightState y.1.1) = j := by
  have := G.height_leftState_add_rightState y.1.1
  have := y.1.2
  omega

/-- A vector of a pair of terms as a chain of the glued complex. -/
def joinHom (i j k : ℤ) (hk : i + j = k) :
    glue (G.data n hε₁ hε₂ hε) (μ₁.chains n hε₁ i) (μ₂.chains n hε₂ j) ⟶ μ.chains n hε k :=
  μ.chainsLift n hε fun y => if h : height D₁ (G.leftState y.1.1) = i then
      glueHom (G.data n hε₁ hε₂ hε)
          (μ₁.chainsProj n hε₁ (@Marking.stateSummand _ _ μ₁ n G.markless_left _ _ h))
          (μ₂.chainsProj n hε₂
            (@Marking.stateSummand _ _ μ₂ n G.markless_right _ _ (G.height_rightState n hk y h))) ≫
        (G.summandIso n hε₁ hε₂ hε _ _ y (G.state_leftState_rightState y.1.1).symm).hom
    else 0

/-- The resolution that a pair of resolutions gives. -/
def gluedSummand (i j k : ℤ) (hk : i + j = k) (y₁ : μ₁.Summand n i) (y₂ : μ₂.Summand n j) :
    μ.Summand n k :=
  @Marking.stateSummand _ _ μ n G.markless (G.state y₁.1.1 y₂.1.1) _
    (by rw [G.height_state, y₁.1.2, y₂.1.2, hk])

/-- A chain of the glued complex as a vector of a pair of terms. -/
def splitHom (i j k : ℤ) (hk : i + j = k) :
    μ.chains n hε k ⟶ glue (G.data n hε₁ hε₂ hε) (μ₁.chains n hε₁ i) (μ₂.chains n hε₂ j) :=
  ∑ y₁ : μ₁.Summand n i, ∑ y₂ : μ₂.Summand n j,
    μ.chainsProj n hε (G.gluedSummand n i j k hk y₁ y₂) ≫
      (G.summandIso n hε₁ hε₂ hε y₁ y₂ (G.gluedSummand n i j k hk y₁ y₂) rfl).inv ≫
        glueHom (G.data n hε₁ hε₂ hε) (μ₁.chainsIncl n hε₁ y₁) (μ₂.chainsIncl n hε₂ y₂)

section Pair

variable {i j k : ℤ} (hk : i + j = k)

lemma joinHom_piProj (y : μ.Summand n k) (y₁ : μ₁.Summand n i) (y₂ : μ₂.Summand n j)
    (hy : y.1.1 = G.state y₁.1.1 y₂.1.1) :
    G.joinHom n hε₁ hε₂ hε i j k hk ≫ μ.chainsProj n hε y =
      glueHom (G.data n hε₁ hε₂ hε) (μ₁.chainsProj n hε₁ y₁)
          (μ₂.chainsProj n hε₂ y₂) ≫
        (G.summandIso n hε₁ hε₂ hε y₁ y₂ y hy).hom := by
  have hl : G.leftState y.1.1 = y₁.1.1 := by rw [hy, G.leftState_state]
  have hr : G.rightState y.1.1 = y₂.1.1 := by rw [hy, G.rightState_state]
  have h : height D₁ (G.leftState y.1.1) = i := by rw [hl, y₁.1.2]
  obtain rfl : y₁ = @Marking.stateSummand _ _ μ₁ n G.markless_left _ _ h :=
    μ₁.eq_stateSummand_of_eq n G.markless_left y₁ h hl.symm
  obtain rfl :
      y₂ = @Marking.stateSummand _ _ μ₂ n G.markless_right _ _ (G.height_rightState n hk y h) :=
    μ₂.eq_stateSummand_of_eq n G.markless_right y₂ _ hr.symm
  rw [joinHom, chainsLift_proj, dif_pos h]

lemma joinHom_piProj_of_ne (y : μ.Summand n k) (h : height D₁ (G.leftState y.1.1) ≠ i) :
    G.joinHom n hε₁ hε₂ hε i j k hk ≫ μ.chainsProj n hε y = 0 := by
  rw [joinHom, chainsLift_proj, dif_neg h]

lemma joinHom_eq_zero (h : ∀ s, height D₁ s ≠ i) : G.joinHom n hε₁ hε₂ hε i j k hk = 0 :=
  hom_chains_ext _ _ _ fun y => by
    rw [G.joinHom_piProj_of_ne n hε₁ hε₂ hε hk y (h _), Limits.zero_comp]

lemma joinHom_splitHom :
    G.joinHom n hε₁ hε₂ hε i j k hk ≫ G.splitHom n hε₁ hε₂ hε i j k hk = 𝟙 _ := by
  rw [splitHom, Preadditive.comp_sum, ← glueHom_id (G.data n hε₁ hε₂ hε),
    ← μ₁.sum_chainsProj_incl n hε₁ i, ← μ₂.sum_chainsProj_incl n hε₂ j]
  refine Eq.trans ?_ (glueHom_sum (G.data n hε₁ hε₂ hε) _ _ _ _).symm
  refine Finset.sum_congr rfl fun y₁ _ => ?_
  rw [Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun y₂ _ => ?_
  rw [← Category.assoc, G.joinHom_piProj n hε₁ hε₂ hε hk _ y₁ y₂ rfl, Category.assoc,
    Iso.hom_inv_id_assoc, glueHom_comp]

lemma joinHom_splitHom_of_ne {i' j' : ℤ} (hk' : i' + j' = k) (h : i ≠ i') :
    G.joinHom n hε₁ hε₂ hε i j k hk ≫ G.splitHom n hε₁ hε₂ hε i' j' k hk' = 0 := by
  rw [splitHom, Preadditive.comp_sum]
  refine Finset.sum_eq_zero fun y₁ _ => ?_
  rw [Preadditive.comp_sum]
  refine Finset.sum_eq_zero fun y₂ _ => ?_
  rw [← Category.assoc, G.joinHom_piProj_of_ne n hε₁ hε₂ hε hk _ ?_, Limits.zero_comp]
  show height D₁ (G.leftState (G.state y₁.1.1 y₂.1.1)) ≠ i
  rw [G.leftState_state, y₁.1.2]
  exact h.symm

lemma splitHom_joinHom_piProj (y : μ.Summand n k) (h : height D₁ (G.leftState y.1.1) = i) :
    G.splitHom n hε₁ hε₂ hε i j k hk ≫ G.joinHom n hε₁ hε₂ hε i j k hk ≫
      μ.chainsProj n hε y = μ.chainsProj n hε y := by
  classical
  let a₁ := @Marking.stateSummand _ _ μ₁ n G.markless_left _ _ h
  let a₂ := @Marking.stateSummand _ _ μ₂ n G.markless_right _ _ (G.height_rightState n hk y h)
  have hy : y = G.gluedSummand n i j k hk a₁ a₂ :=
    μ.eq_stateSummand_of_eq n G.markless y _ (G.state_leftState_rightState y.1.1).symm
  obtain ⟨c₁, c₂, rfl⟩ : ∃ c₁ c₂, y = G.gluedSummand n i j k hk c₁ c₂ := ⟨a₁, a₂, hy⟩
  clear hy
  rw [G.joinHom_piProj n hε₁ hε₂ hε hk _ c₁ c₂ rfl, splitHom, Preadditive.sum_comp,
    Finset.sum_eq_single c₁ ?_ fun h => absurd (Finset.mem_univ _) h]
  · rw [Preadditive.sum_comp, Finset.sum_eq_single c₂ ?_ fun h => absurd (Finset.mem_univ _) h]
    · rw [Category.assoc, Category.assoc, ← Category.assoc (glueHom _ _ _), ← glueHom_comp,
        chainsIncl_proj_self, chainsIncl_proj_self, glueHom_id, Category.id_comp, Iso.inv_hom_id,
        Category.comp_id]
    · intro y₂ _ hne
      rw [Category.assoc, Category.assoc, ← Category.assoc (glueHom _ _ _), ← glueHom_comp,
        chainsIncl_proj_ne _ _ _ hne, glueHom_zero_right, Limits.zero_comp, Limits.comp_zero,
        Limits.comp_zero]
  · intro y₁ _ hne
    rw [Preadditive.sum_comp]
    refine Finset.sum_eq_zero fun y₂ _ => ?_
    rw [Category.assoc, Category.assoc, ← Category.assoc (glueHom _ _ _), ← glueHom_comp,
      chainsIncl_proj_ne _ _ _ hne, glueHom_zero_left, Limits.zero_comp, Limits.comp_zero,
      Limits.comp_zero]

end Pair

variable (D₁) in
/-- The degrees of the first complex. -/
def heights : Finset ℤ :=
  Finset.univ.image fun s : Finset (Fin D₁.numCrossings) => height D₁ s

lemma sum_splitHom_joinHom (k : ℤ) :
    ∑ a : heights D₁, G.splitHom n hε₁ hε₂ hε a (k - a) k (by omega) ≫
      G.joinHom n hε₁ hε₂ hε a (k - a) k (by omega) = 𝟙 _ := by
  refine hom_chains_ext _ _ _ fun y => ?_
  rw [Preadditive.sum_comp, Category.id_comp]
  rw [Finset.sum_eq_single (⟨height D₁ (G.leftState y.1.1),
    Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩ : heights D₁)]
  · rw [Category.assoc, G.splitHom_joinHom_piProj n hε₁ hε₂ hε _ y rfl]
  · intro i _ hne
    rw [Category.assoc, G.joinHom_piProj_of_ne n hε₁ hε₂ hε _ y fun e => hne (Subtype.ext e.symm),
      Limits.comp_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

/-! ### The differential -/

section Differential

variable {i j k : ℤ}

lemma gluedTensor_glueHom {M N : MatrixFactorization n (boundaryPotential n ε₁)}
    {M' N' : MatrixFactorization n (boundaryPotential n ε₂)} (f : M ⟶ N) (g : M' ⟶ N')
    (P : N.Carrier →ₗ[MvPolynomial (Fin b₁) ℚ]
      (koszulModule μ₁.InternalMark (Fin b₁) fun _ : Finset (Fin μ₁.numRows) => (0 : ℤ)).Carrier)
    (Q : N'.Carrier →ₗ[MvPolynomial (Fin b₂) ℚ]
      (koszulModule μ₂.InternalMark (Fin b₂) fun _ : Finset (Fin μ₂.numRows) => (0 : ℤ)).Carrier)
    (v : M.Index × M'.Index →₀ MvPolynomial ι (MvPolynomial (Fin b) ℚ)) :
    G.gluedTensor n hε₁ hε₂ hε P Q ((glueHom (G.data n hε₁ hε₂ hε) f g).1 v) =
      G.gluedTensor n hε₁ hε₂ hε (P ∘ₗ f.1) (Q ∘ₗ g.1) v := by
  refine (G.gluedTensor_apply n hε₁ hε₂ hε P Q _).trans
    (Eq.trans ?_ (G.gluedTensor_apply n hε₁ hε₂ hε (P ∘ₗ f.1) (Q ∘ₗ g.1) v).symm)
  rw [← tensorMap_comp (G.data n hε₁ hε₂ hε).left (G.data n hε₁ hε₂ hε).right f.1 P g.1 Q]
  rfl

/-- Glued maps to shifted Koszul factorizations, as glued chains. -/
lemma gluedMap_glueHom_shift {M : MatrixFactorization n (boundaryPotential n ε₁)}
    {M' : MatrixFactorization n (boundaryPotential n ε₂)}
    {x₁ y₁ : Fin μ₁.numRows → μ₁.Ring} {x₂ y₂ : Fin μ₂.numRows → μ₂.Ring}
    {d₁ : Fin μ₁.numRows → ℤ} {d₂ : Fin μ₂.numRows → ℤ} {o₁ o₂ : ℤ}
    (hw₁ : ∑ r, x₁ r * y₁ r = C (boundaryPotential n ε₁))
    (hx₁ : ∀ r, HasTotalDegree (x₁ r) (n + 1 - d₁ r))
    (hy₁ : ∀ r, HasTotalDegree (y₁ r) (n + 1 + d₁ r))
    (hw₂ : ∑ r, x₂ r * y₂ r = C (boundaryPotential n ε₂))
    (hx₂ : ∀ r, HasTotalDegree (x₂ r) (n + 1 - d₂ r))
    (hy₂ : ∀ r, HasTotalDegree (y₂ r) (n + 1 + d₂ r)) (p p' : ZMod 2) (q q' : ℤ)
    (f : M ⟶ (koszulFactorization x₁ y₁ d₁ o₁ hw₁ hx₁ hy₁).shift p q)
    (g : M' ⟶ (koszulFactorization x₂ y₂ d₂ o₂ hw₂ hx₂ hy₂).shift p' q')
    (v : M.Index × M'.Index →₀ MvPolynomial ι (MvPolynomial (Fin b) ℚ)) :
    G.gluedMap n hε₁ hε₂ hε ((glueHom (G.data n hε₁ hε₂ hε) f g).1 v) =
      G.gluedMap n hε₁ hε₂ hε (tensorMap (G.data n hε₁ hε₂ hε).left (G.data n hε₁ hε₂ hε).right
        (N := koszulModule μ₁.InternalMark (Fin b₁) fun _ : Finset (Fin μ₁.numRows) => (0 : ℤ))
        (N' := koszulModule μ₂.InternalMark (Fin b₂) fun _ : Finset (Fin μ₂.numRows) => (0 : ℤ))
        f.1 g.1 v) := by
  have h := LinearMap.congr_fun (tensorMap_shift_koszul (G.data n hε₁ hε₂ hε).left
    (G.data n hε₁ hε₂ hε).right (o₁ := o₁) (o₂ := o₂) hw₁ hx₁ hy₁ hw₂ hx₂ hy₂ p p' q q'
    (fun _ => 0) (fun _ => 0) f.1 g.1) v
  have e : (glueHom (G.data n hε₁ hε₂ hε) f g).1 v =
      tensorMap (G.data n hε₁ hε₂ hε).left (G.data n hε₁ hε₂ hε).right f.1 g.1 v :=
    glueHom_apply (G.data n hε₁ hε₂ hε) f g v
  exact congrArg (fun x => G.gluedMap n hε₁ hε₂ hε x) (e.trans h)

lemma gluedMap_glueHom_summand {M : MatrixFactorization n (boundaryPotential n ε₁)}
    {M' : MatrixFactorization n (boundaryPotential n ε₂)} (y₁ : μ₁.Summand n i)
    (y₂ : μ₂.Summand n j) (f : M ⟶ μ₁.summand n hε₁ i y₁) (g : M' ⟶ μ₂.summand n hε₂ j y₂)
    (v : M.Index × M'.Index →₀ MvPolynomial ι (MvPolynomial (Fin b) ℚ)) :
    G.gluedMap n hε₁ hε₂ hε ((glueHom (G.data n hε₁ hε₂ hε) f g).1 v) =
      G.gluedMap n hε₁ hε₂ hε (tensorMap (G.data n hε₁ hε₂ hε).left (G.data n hε₁ hε₂ hε).right
        (N := koszulModule μ₁.InternalMark (Fin b₁) fun _ : Finset (Fin μ₁.numRows) => (0 : ℤ))
        (N' := koszulModule μ₂.InternalMark (Fin b₂) fun _ : Finset (Fin μ₂.numRows) => (0 : ℤ))
        f.1 g.1 v) := by
  revert f g
  unfold Marking.summand Marking.koszulPart
  intro f g
  exact G.gluedMap_glueHom_shift n hε₁ hε₂ hε _ _ _ _ _ _ _ _ _ _ f g v

lemma joinHom_apply (hk : i + j = k) (v : (μ₁.chains n hε₁ i).Index × (μ₂.chains n hε₂ j).Index →₀
    MvPolynomial ι (MvPolynomial (Fin b) ℚ)) (y : μ.Summand n k) :
    (G.joinHom n hε₁ hε₂ hε i j k hk).1 v y =
      G.pairValue n hε₁ hε₂ hε i j v (G.leftState y.1.1) (G.rightState y.1.1) := by
  by_cases h : height D₁ (G.leftState y.1.1) = i
  · have hr := G.height_rightState n hk y h
    refine (LinearMap.congr_fun (congrArg Subtype.val (G.joinHom_piProj n hε₁ hε₂ hε hk y
      (@Marking.stateSummand _ _ μ₁ n G.markless_left _ _ h)
      (@Marking.stateSummand _ _ μ₂ n G.markless_right _ _ hr)
      (G.state_leftState_rightState y.1.1).symm)) v).trans ?_
    refine (G.summandIso_hom_apply n hε₁ hε₂ hε _ _ y
      (G.state_leftState_rightState y.1.1).symm _).trans ?_
    have e₁ : μ₁.stateChainsProj n hε₁ G.markless_left i (G.leftState y.1.1) =
        (μ₁.chainsProj n hε₁ (@Marking.stateSummand _ _ μ₁ n G.markless_left _ _ h)).1 := dif_pos h
    have e₂ : μ₂.stateChainsProj n hε₂ G.markless_right j (G.rightState y.1.1) =
        (μ₂.chainsProj n hε₂ (@Marking.stateSummand _ _ μ₂ n G.markless_right _ _ hr)).1 :=
      dif_pos hr
    refine Eq.trans ?_ (G.gluedTensor_apply n hε₁ hε₂ hε _ _ v).symm
    rw [e₁, e₂]
    exact G.gluedMap_glueHom_summand n hε₁ hε₂ hε _ _
      (μ₁.chainsProj n hε₁ (@Marking.stateSummand _ _ μ₁ n G.markless_left _ _ h))
      (μ₂.chainsProj n hε₂ (@Marking.stateSummand _ _ μ₂ n G.markless_right _ _ hr)) v
  · refine (LinearMap.congr_fun (congrArg Subtype.val
      (G.joinHom_piProj_of_ne n hε₁ hε₂ hε hk y h)) v).trans ?_
    rw [pairValue, μ₁.stateChainsProj_of_ne n hε₁ G.markless_left h]
    exact (G.gluedTensorLeft n hε₁ hε₂ hε _ v).map_zero.symm

lemma joinHom_comp_cubeDifferential (hk : i + j = k) :
    G.joinHom n hε₁ hε₂ hε i j k hk ≫ μ.cubeDifferential n hε k =
      glueHom (G.data n hε₁ hε₂ hε) (𝟙 _) (μ₂.cubeDifferential n hε₂ j) ≫
          G.joinHom n hε₁ hε₂ hε i (j + 1) (k + 1) (by omega) +
        (j.negOnePow : ℤ) •
          (glueHom (G.data n hε₁ hε₂ hε) (μ₁.cubeDifferential n hε₁ i) (𝟙 _) ≫
            G.joinHom n hε₁ hε₂ hε (i + 1) j (k + 1) (by omega)) := by
  refine MatrixFactorization.hom_ext (LinearMap.ext fun v => funext fun y => ?_)
  show μ.cubeMap n hε k ((G.joinHom n hε₁ hε₂ hε i j k hk).1 v) y =
    (G.joinHom n hε₁ hε₂ hε i (j + 1) (k + 1) (by omega)).1
        ((glueHom (G.data n hε₁ hε₂ hε) (𝟙 _) (μ₂.cubeDifferential n hε₂ j)).1 v) y +
      (j.negOnePow : ℤ) • (G.joinHom n hε₁ hε₂ hε (i + 1) j (k + 1) (by omega)).1
        ((glueHom (G.data n hε₁ hε₂ hε) (μ₁.cubeDifferential n hε₁ i) (𝟙 _)).1 v) y
  refine Eq.trans ?_ (add_comm _ _)
  refine Eq.trans ?_ (congrArg₂ (· + ·)
    (congrArg _ (G.joinHom_apply n hε₁ hε₂ hε (by omega) _ y)).symm
    (G.joinHom_apply n hε₁ hε₂ hε (by omega) _ y).symm)
  refine (μ.cubeMap_apply n hε k _ y).trans ?_
  refine Eq.trans (Finset.sum_congr rfl fun c _ => ?_)
    ((G.sum_edge_pairValue n hε₁ hε₂ hε i j v y.1.1).trans ?_)
  · by_cases h : Marking.EndsAt D y.1.1 c
    · rw [dif_pos h, if_pos h]
      exact congrArg (fun g : Finset (Fin μ.numRows) → μ.Ring =>
        edgeSign D y.1.1 c • μ.neighbourMap n y.1.1 c g)
        (G.joinHom_apply n hε₁ hε₂ hε hk v _)
    · rw [dif_neg h, if_neg h]
  refine congrArg₂ (fun a b : Finset (Fin μ.numRows) → μ.Ring => a + b) (congrArg _ ?_) ?_
  · refine Eq.trans ?_ (G.gluedTensor_glueHom n hε₁ hε₂ hε (μ₁.cubeDifferential n hε₁ i) (𝟙 _)
      (μ₁.stateChainsProj n hε₁ G.markless_left (i + 1) (G.leftState y.1.1))
      (μ₂.stateChainsProj n hε₂ G.markless_right j (G.rightState y.1.1)) v).symm
    exact congrArg₂ (fun P Q => G.gluedTensor n hε₁ hε₂ hε P Q v) rfl (LinearMap.comp_id _).symm
  · refine Eq.trans ?_ (G.gluedTensor_glueHom n hε₁ hε₂ hε (𝟙 _) (μ₂.cubeDifferential n hε₂ j)
      (μ₁.stateChainsProj n hε₁ G.markless_left i (G.leftState y.1.1))
      (μ₂.stateChainsProj n hε₂ G.markless_right (j + 1) (G.rightState y.1.1)) v).symm
    exact congrArg₂ (fun P Q => G.gluedTensor n hε₁ hε₂ hε P Q v) (LinearMap.comp_id _).symm rfl

end Differential

/-! ### The complex -/

/-- A vector of a pair of terms as a chain of the glued complex, up to homotopy. -/
def joinClass (i j k : ℤ) (hk : i + j = k) :
    ((glueFunctor (G.data n hε₁ hε₂ hε)).obj ((μ₁.homotopyCube n hε₁).X i)).obj
        ((μ₂.homotopyCube n hε₂).X j) ⟶ (μ.homotopyCube n hε).X k :=
  (CategoryTheory.Quotient.functor _).map (G.joinHom n hε₁ hε₂ hε i j k hk)

/-- A chain of the glued complex as a vector of a pair of terms, up to homotopy. -/
def splitClass (i j k : ℤ) (hk : i + j = k) :
    (μ.homotopyCube n hε).X k ⟶
      ((glueFunctor (G.data n hε₁ hε₂ hε)).obj ((μ₁.homotopyCube n hε₁).X i)).obj
        ((μ₂.homotopyCube n hε₂).X j) :=
  (CategoryTheory.Quotient.functor _).map (G.splitHom n hε₁ hε₂ hε i j k hk)

lemma sum_splitClass_joinClass (k : ℤ) :
    ∑ a : heights D₁, G.splitClass n hε₁ hε₂ hε a (k - a) k (by omega) ≫
      G.joinClass n hε₁ hε₂ hε a (k - a) k (by omega) = 𝟙 _ := by
  let Q := CategoryTheory.Quotient.functor (homotopic n (boundaryPotential n ε))
  calc
    _ = ∑ a : heights D₁, Q.map (G.splitHom n hε₁ hε₂ hε a (k - a) k (by omega) ≫
        G.joinHom n hε₁ hε₂ hε a (k - a) k (by omega)) :=
      Finset.sum_congr rfl fun i _ => (Q.map_comp _ _).symm
    _ = Q.map (𝟙 (μ.chains n hε k)) := by
      rw [← Functor.map_sum, G.sum_splitHom_joinHom n hε₁ hε₂ hε k]
    _ = _ := Q.map_id _

lemma joinClass_comp_d (i j k : ℤ) (hk : i + j = k) :
    G.joinClass n hε₁ hε₂ hε i j k hk ≫ (μ.homotopyCube n hε).d k (k + 1) =
      ((glueFunctor (G.data n hε₁ hε₂ hε)).obj ((μ₁.homotopyCube n hε₁).X i)).map
          ((μ₂.homotopyCube n hε₂).d j (j + 1)) ≫
          G.joinClass n hε₁ hε₂ hε i (j + 1) (k + 1) (by omega) +
        j.negOnePow • (((glueFunctor (G.data n hε₁ hε₂ hε)).map
          ((μ₁.homotopyCube n hε₁).d i (i + 1))).app ((μ₂.homotopyCube n hε₂).X j) ≫
            G.joinClass n hε₁ hε₂ hε (i + 1) j (k + 1) (by omega)) := by
  let Q := CategoryTheory.Quotient.functor (homotopic n (boundaryPotential n ε))
  rw [homotopyCube_d, homotopyCube_d, homotopyCube_d, Units.smul_def]
  refine (Q.map_comp _ _).symm.trans
    ((congrArg Q.map (G.joinHom_comp_cubeDifferential n hε₁ hε₂ hε hk)).trans ?_)
  rw [Functor.map_add, Functor.map_zsmul, Functor.map_comp, Functor.map_comp]
  rfl

lemma joinClass_splitClass (i j k : ℤ) (hk : i + j = k) :
    G.joinClass n hε₁ hε₂ hε i j k hk ≫ G.splitClass n hε₁ hε₂ hε i j k hk = 𝟙 _ :=
  ((CategoryTheory.Quotient.functor _).map_comp _ _).symm.trans
    ((congrArg _ (G.joinHom_splitHom n hε₁ hε₂ hε hk)).trans
      ((CategoryTheory.Quotient.functor _).map_id _))

lemma joinClass_splitClass_of_ne (i j i' j' k : ℤ) (hk : i + j = k) (hk' : i' + j' = k)
    (h : i ≠ i') :
    G.joinClass n hε₁ hε₂ hε i j k hk ≫ G.splitClass n hε₁ hε₂ hε i' j' k hk' = 0 :=
  ((CategoryTheory.Quotient.functor _).map_comp _ _).symm.trans
    ((congrArg _ (G.joinHom_splitHom_of_ne n hε₁ hε₂ hε hk hk' h)).trans
      ((CategoryTheory.Quotient.functor _).map_zero _ _))

/-- The complex of a glued marking is the total complex of the complexes of the two. -/
def cubeIso :
    Canon.BoundedTotal.total (glueFunctor (G.data n hε₁ hε₂ hε)) (μ₁.homotopyCube n hε₁)
      (heights D₁) (μ₂.homotopyCube n hε₂) ≅ μ.homotopyCube n hε :=
  Canon.BoundedTotal.isoOfDecomposition _ _ (G.joinClass n hε₁ hε₂ hε)
    (G.splitClass n hε₁ hε₂ hε)
    (fun i j k hk h => by
      rw [joinClass, G.joinHom_eq_zero n hε₁ hε₂ hε hk fun s e => h
        (Finset.mem_image.2 ⟨s, Finset.mem_univ _, e⟩)]
      exact (CategoryTheory.Quotient.functor _).map_zero _ _)
    (G.joinClass_splitClass n hε₁ hε₂ hε) (G.joinClass_splitClass_of_ne n hε₁ hε₂ hε)
    (G.sum_splitClass_joinClass n hε₁ hε₂ hε) (G.joinClass_comp_d n hε₁ hε₂ hε)

lemma joinHom_eq_zero' {i j k : ℤ} (hk : i + j = k) (h : ∀ s, height D₂ s ≠ j) :
    G.joinHom n hε₁ hε₂ hε i j k hk = 0 :=
  hom_chains_ext _ _ _ fun y => by
    rw [G.joinHom_piProj_of_ne n hε₁ hε₂ hε hk y fun e => h _ (G.height_rightState n hk y e),
      Limits.zero_comp]

lemma sum_splitHom_joinHom' (k : ℤ) :
    ∑ a : heights D₂, G.splitHom n hε₁ hε₂ hε (k - a) a k (by omega) ≫
      G.joinHom n hε₁ hε₂ hε (k - a) a k (by omega) = 𝟙 _ := by
  refine hom_chains_ext _ _ _ fun y => ?_
  rw [Preadditive.sum_comp, Category.id_comp]
  have hy := G.height_leftState_add_rightState y.1.1
  have hk := y.1.2
  rw [Finset.sum_eq_single (⟨height D₂ (G.rightState y.1.1),
    Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩ : heights D₂)]
  · rw [Category.assoc, G.splitHom_joinHom_piProj n hε₁ hε₂ hε _ y]
    show height D₁ (G.leftState y.1.1) = k - height D₂ (G.rightState y.1.1)
    omega
  · intro a _ hne
    rw [Category.assoc, G.joinHom_piProj_of_ne n hε₁ hε₂ hε _ y fun e => hne (Subtype.ext (by
      show (a : ℤ) = height D₂ (G.rightState y.1.1)
      omega)), Limits.comp_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

lemma sum_splitClass_joinClass' (k : ℤ) :
    ∑ a : heights D₂, G.splitClass n hε₁ hε₂ hε (k - a) a k (by omega) ≫
      G.joinClass n hε₁ hε₂ hε (k - a) a k (by omega) = 𝟙 _ := by
  let Q := CategoryTheory.Quotient.functor (homotopic n (boundaryPotential n ε))
  calc
    _ = ∑ a : heights D₂, Q.map (G.splitHom n hε₁ hε₂ hε (k - a) a k (by omega) ≫
        G.joinHom n hε₁ hε₂ hε (k - a) a k (by omega)) :=
      Finset.sum_congr rfl fun i _ => (Q.map_comp _ _).symm
    _ = Q.map (𝟙 (μ.chains n hε k)) := by
      rw [← Functor.map_sum, G.sum_splitHom_joinHom' n hε₁ hε₂ hε k]
    _ = _ := Q.map_id _

/-- The complex of a glued marking is also the total complex with the two in the other order. -/
def cubeIsoFlip :
    Canon.BoundedTotal.total (glueFunctor (G.data n hε₁ hε₂ hε)).flip (μ₂.homotopyCube n hε₂)
      (heights D₂) (μ₁.homotopyCube n hε₁) ≅ μ.homotopyCube n hε :=
  Canon.BoundedTotal.isoOfDecompositionFlip _ _ (G.joinClass n hε₁ hε₂ hε)
    (G.splitClass n hε₁ hε₂ hε)
    (fun i j k hk h => by
      rw [joinClass, G.joinHom_eq_zero' n hε₁ hε₂ hε hk fun s e => h
        (Finset.mem_image.2 ⟨s, Finset.mem_univ _, e⟩)]
      exact (CategoryTheory.Quotient.functor _).map_zero _ _)
    (G.joinClass_splitClass n hε₁ hε₂ hε) (G.joinClass_splitClass_of_ne n hε₁ hε₂ hε)
    (G.sum_splitClass_joinClass' n hε₁ hε₂ hε) (G.joinClass_comp_d n hε₁ hε₂ hε)

end GluedMarking

end Canon.LinkHomology.KhovanovRozansky

end
