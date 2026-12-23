/-
The pushforward of the twisted locus of a cap composed with its cup.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Loci.CapPairTwist
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.BubbleTwist
import Canon.Lemmas.StatementNotions.KernelCalculus.CautisKamnitzer.Sheaves.BubblePushforward
import Canon.Lemmas.StatementNotions.KernelCalculus.EquivariantSheaf.PushforwardExtension
import Canon.Lemmas.StatementNotions.KernelCalculus.EquivariantSheaf.SubquotientIdeal

/-!
# The pushforward of the twisted locus of a cap composed with its cup

Over two charts of words with a pair of letters inserted, `E_i ⊗ E_{i+1}^∨` changes by `-t ^ 2` and
the sequence `0 → O_W ⊗ E_i ⊗ E_{i+1}^∨ → O_W ⊗ P ⊗ E_{i+1}^∨ → O_W → 0` connects the unit to the
class `-t`.  So the middle sheaf has no derived pushforward, and that of the first is the
structure sheaf of the diagonal shifted by one.

## Main results

* `KernelCalculus.CautisKamnitzer.isZero_pushforwardSnd_bubblePlaneSheaf`: the middle sheaf has no
  pushforward.
* `KernelCalculus.CautisKamnitzer.nonempty_pushforwardSnd_bubbleTwistSheaf_iso`: the pushforward of
  the first. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GradedRingDiagram
  KernelCalculus.AlgebraicGeometry.GradedRingDiagram Subquotient Matrix

open scoped TensorProduct

namespace KernelCalculus.CautisKamnitzer

open _root_.CautisKamnitzer

open KernelCalculus

open Chain

/-- If a triangulated functor kills the middle term of a short exact sequence, its value at the
first term is that at the third, shifted by `-1`. -/
theorem nonempty_obj_single_iso_shift {A D : Type*} [Category* A] [Abelian A]
    [HasDerivedCategory A] [Category* D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] (F : DerivedCategory A ⥤ D)
    [F.CommShift ℤ] [F.IsTriangulated] {S : ShortComplex A} (hS : S.ShortExact) {L M K : A}
    (hL : S.X₁ = L) (hM : S.X₂ = M) (hK : S.X₃ = K)
    (h : IsZero (F.obj ((DerivedCategory.singleFunctor A 0).obj M))) {Z : D}
    (e : F.obj ((DerivedCategory.singleFunctor A 0).obj K) ≅ Z) :
    Nonempty (F.obj ((DerivedCategory.singleFunctor A 0).obj L) ≅ Z⟦(-1 : ℤ)⟧) := by
  subst hL hM hK
  let T := F.mapTriangle.obj hS.singleTriangle
  have : IsIso T.mor₃ := (Pretriangulated.Triangle.isZero₂_iff_isIso₃ T
    (F.map_distinguished _ hS.singleTriangle_distinguished)).1 h
  exact ⟨((shiftEquiv D (1 : ℤ)).unitIso.app _) ≪≫
    (shiftFunctor _ (-1 : ℤ)).mapIso ((asIso T.mor₃).symm ≪≫ e)⟩

variable {N n : ℕ} (hN : n + 2 ≤ N) (hn : n ≤ N) (d : ℤ) (w : Fin 2 → ℤ) (i : Fin (n + 1))

/-- The data of `P` are quasi-coherent. -/
theorem isQuasicoherent_planeData : (planeData hN d w i).IsQuasicoherent :=
  ⟨generatedAbove_member hN d w (i + 2), generatedAbove_member hN d w i⟩

/-- **The sheaf `O_W ⊗ P ⊗ E_{i+1}^∨` is coherent.** -/
theorem isCoherent_bubblePlaneSheaf [IsNoetherianFlat (bubbleDiagram hN hn d w)] :
    IsCoherent (bubblePlaneSheaf hN hn d w i) :=
  Subquotient.isCoherent_toModule
    ((((isQuasicoherent_planeData hN d w i).tensor
      (isQuasicoherent_dualLineData hN d w i.succ)).pullback (bubbleFst hN hn d w)).restrictTo
        (hI := fun h x hx => res_mem_bubbleIdeal hN hn d w h x hx)
        fun h => bubbleIdeal_le_span hN hn d w h)

variable {hN hn d w i}

/-- Pullback commutes with restriction. -/
theorem res_comp_bubbleVec {U U' : ChartSet (n + 2) × (ChartSet n × ChartSet n)} (h : U ≤ U')
    {κ : Type} (v : κ → chartOverlap hN U.1) :
    (bubbleDiagram hN hn d w).res h ∘ bubbleVec v = bubbleVec (chartRes hN h.1 ∘ v) :=
  funext fun p => (bubbleFst hN hn d w).natural h (v p)

/-- Restriction of a pulled back product. -/
theorem res_comp_bubbleVec_mul {U U' : ChartSet (n + 2) × (ChartSet n × ChartSet n)} (h : U ≤ U')
    (e c : Fin 2 × Fin N → chartOverlap hN U.1) :
    (bubbleDiagram hN hn d w).res h ∘
        bubbleVec (fun p : (Fin 2 × Fin N) × Fin 2 × Fin N => e p.1 * c p.2) =
      bubbleVec (fun p : (Fin 2 × Fin N) × Fin 2 × Fin N =>
        (chartRes hN h.1 ∘ e) p.1 * (chartRes hN h.1 ∘ c) p.2) :=
  (res_comp_bubbleVec _ _).trans
    (congrArg bubbleVec (funext fun _ => map_mul (chartRes hN h.1) _ _))

/-- The trace commutes with restriction. -/
theorem diagSum_res_comp {U U' : ChartSet (n + 2) × (ChartSet n × ChartSet n)} (h : U ≤ U')
    (v : (Fin 2 × Fin N) × Fin 2 × Fin N → (bubbleDiagram hN hn d w).ring U) :
    diagSum _ ((bubbleDiagram hN hn d w).res h ∘ v) =
      (bubbleDiagram hN hn d w).res h (diagSum _ v) :=
  (diagSum_apply _).trans
    ((map_sum ((bubbleDiagram hN hn d w).res h) (fun p => v (p, p)) _).symm.trans
      (congrArg _ (diagSum_apply v).symm))

/-- The value of a pulled back tensor at a pulled back tensor of forms. -/
theorem bubbleVec_mul_dotProduct {U : ChartSet (n + 2) × (ChartSet n × ChartSet n)}
    (a x b y : Fin 2 × Fin N → chartOverlap hN U.1) :
    bubbleVec (hn := hn) (d := d) (w := w)
          (fun p : (Fin 2 × Fin N) × Fin 2 × Fin N => a p.1 * b p.2) ⬝ᵥ
        bubbleVec (fun p => x p.1 * y p.2) =
      (bubbleFst hN hn d w).app U ((a ⬝ᵥ x) * (b ⬝ᵥ y)) :=
  (((bubbleFst hN hn d w).app U).toRingHom.map_dotProduct _ _).symm.trans
    (congrArg _ (dotProduct_prod_mul a x b y))

namespace IsPlaneBasis

variable {U : ChartSet (n + 2) × (ChartSet n × ChartSet n)}
  {c₀ e₀ c₁ e₁ : Fin 2 × Fin N → chartOverlap hN U.1} {η₀ η₁ : ℤ}
  (h : IsPlaneBasis hN d w i U.1 c₀ e₀ c₁ e₁ η₀ η₁)

include h

/-- On the locus `E_i ⊗ E_{i+1}^∨` is cyclic. -/
theorem isCyclicBy_bubble : (bubbleTwistData hN hn d w i).IsCyclicBy U
    (bubbleVec fun p => e₀ p.1 * c₁ p.2) (bubbleVec fun p => c₀ p.1 * e₁ p.2) (η₀ + -η₁)
      (bubbleIdeal hN hn d w i U) :=
  h.isTrivialisedBy_bubble.isCyclicBy_restrictTo _
    (fun h x hx => res_mem_bubbleIdeal hN hn d w h x hx)
       fun x hx e => coeff_mem_bubbleIdeal hN hn d w x hx e

/-- The lift of the unit is a section of weight zero. -/
theorem bubbleVec_mem_weightPart :
    bubbleVec (fun p => e₁ p.1 * c₁ p.2) ∈ (bubblePlaneData hN hn d w i).weightPart
      (⟨U, 0⟩ : (bubbleDiagram hN hn d w).Site) :=
  ⟨h.bubbleVec_mem_num, fun p => (bubbleFst hN hn d w).app_mem_piece (h.isHomogeneous_mul p)⟩

/-- The lift goes to the unit. -/
theorem totMap_bubblePlaneToStructure :
    totStructureEquiv (bubbleIdeal hN hn d w i)
        (fun h x hx => res_mem_bubbleIdeal hN hn d w h x hx) U
        (fun _ x hx e => coeff_mem_bubbleIdeal hN hn d w x hx e)
        (totMap U (bubblePlaneToStructure hN hn d w i).toHom
          (totOf (bubblePlaneSheaf hN hn d w i) U 0
            (Submodule.Quotient.mk ⟨_, h.bubbleVec_mem_weightPart⟩))) = 1 := by
  rw [totStructureEquiv_apply]
  refine (congrArg (totStructureValue _ _ U) (totMapLin_totOf _ _ _)).trans ?_
  refine (totStructureValue_totOf _ _ _ _ _).trans ?_
  rw [LinearHom.toHom_app_mk]
  exact (congrArg (Ideal.Quotient.mk _) h.diagSum_bubbleVec_mul).trans (map_one _)

/-- **Restriction in the values at bases.** -/
theorem totEquiv_totRes_bubble {U' : ChartSet (n + 2) × (ChartSet n × ChartSet n)}
    {C₀ E₀ C₁ E₁ : Fin 2 × Fin N → chartOverlap hN U'.1} {θ₀ θ₁ : ℤ}
    (h' : IsPlaneBasis hN d w i U'.1 C₀ E₀ C₁ E₁ θ₀ θ₁) (hUU : U ≤ U')
    (x : Tot (bubbleTwistSheaf hN hn d w i) U) {a : (bubbleDiagram hN hn d w).ring U}
    (ha : h.isCyclicBy_bubble.totEquiv x = Ideal.Quotient.mk _ a) :
    h'.isCyclicBy_bubble.totEquiv (totRes (bubbleTwistSheaf hN hn d w i) hUU x) =
      Ideal.Quotient.mk _ ((bubbleDiagram hN hn d w).res hUU a *
        (bubbleFst hN hn d w).app U' ((C₀ ⬝ᵥ (chartRes hN hUU.1 ∘ e₀)) *
          (E₁ ⬝ᵥ (chartRes hN hUU.1 ∘ c₁)))) :=
  (h.isCyclicBy_bubble.totEquiv_totRes h'.isCyclicBy_bubble hUU
    (fun y hy => res_mem_bubbleIdeal hN hn d w hUU y hy) x ha).trans
      (congrArg (fun t => Ideal.Quotient.mk _ ((bubbleDiagram hN hn d w).res hUU a * t))
        ((congrArg _ (res_comp_bubbleVec_mul hUU e₀ c₁)).trans (bubbleVec_mul_dotProduct _ _ _ _)))

/-- Restriction in the values at restricted bases. -/
theorem totEquiv_totRes_bubble_self {U' : ChartSet (n + 2) × (ChartSet n × ChartSet n)}
    (hUU : U ≤ U') (h' : IsPlaneBasis hN d w i U'.1 (chartRes hN hUU.1 ∘ c₀)
      (chartRes hN hUU.1 ∘ e₀) (chartRes hN hUU.1 ∘ c₁) (chartRes hN hUU.1 ∘ e₁) η₀ η₁)
    (x : Tot (bubbleTwistSheaf hN hn d w i) U) {a : (bubbleDiagram hN hn d w).ring U}
    (ha : h.isCyclicBy_bubble.totEquiv x = Ideal.Quotient.mk _ a) :
    h'.isCyclicBy_bubble.totEquiv (totRes (bubbleTwistSheaf hN hn d w i) hUU x) =
      Ideal.Quotient.mk _ ((bubbleDiagram hN hn d w).res hUU a) := by
  refine (h.totEquiv_totRes_bubble h' hUU x ha).trans ?_
  rw [h'.basis₀.2.1, dotProduct_comm, h'.basis₁.2.1, mul_one]
  exact congrArg (Ideal.Quotient.mk _) ((congrArg (_ * ·) (map_one _)).trans (mul_one _))

/-- **The difference of the lifts on both charts** is a section of `O_W ⊗ E_i ⊗ E_{i+1}^∨`. -/
theorem exists_connectingSection {U₁ U' : ChartSet (n + 2) × (ChartSet n × ChartSet n)}
    {c₀' e₀' c₁' e₁' : Fin 2 × Fin N → chartOverlap hN U₁.1} {η₀' η₁' : ℤ}
    (h₁ : IsPlaneBasis hN d w i U₁.1 c₀' e₀' c₁' e₁' η₀' η₁') (hU : U ≤ U') (hU₁ : U₁ ≤ U')
    (h' : IsPlaneBasis hN d w i U'.1 (chartRes hN hU.1 ∘ c₀) (chartRes hN hU.1 ∘ e₀)
      (chartRes hN hU.1 ∘ c₁) (chartRes hN hU.1 ∘ e₁) η₀ η₁) :
    ∃ z : Tot (bubbleTwistSheaf hN hn d w i) U',
      totMap U' (bubbleTwistToPlane hN hn d w i).toHom z =
          totRes (bubblePlaneSheaf hN hn d w i) hU₁
              (totOf _ U₁ 0 (Submodule.Quotient.mk ⟨_, h₁.bubbleVec_mem_weightPart⟩)) -
            totRes (bubblePlaneSheaf hN hn d w i) hU
              (totOf _ U 0 (Submodule.Quotient.mk ⟨_, h.bubbleVec_mem_weightPart⟩)) ∧
        h'.isCyclicBy_bubble.totEquiv z = Ideal.Quotient.mk _ ((bubbleFst hN hn d w).app U'
          (((chartRes hN hU.1 ∘ c₀) ⬝ᵥ (chartRes hN hU₁.1 ∘ e₁')) *
            ((chartRes hN hU.1 ∘ e₁) ⬝ᵥ (chartRes hN hU₁.1 ∘ c₁')))) := by
  obtain ⟨y₀, hy₀, ey₀⟩ := totRes_totOf_mk (S := bubblePlaneData hN hn d w i) hU
    ⟨_, h.bubbleVec_mem_weightPart⟩
  obtain ⟨y₁, hy₁, ey₁⟩ := totRes_totOf_mk (S := bubblePlaneData hN hn d w i) hU₁
    ⟨_, h₁.bubbleVec_mem_weightPart⟩
  let T := h'.isTrivialisedBy_bubble (hn := hn)
  refine ⟨totOf _ U' 0 (Submodule.Quotient.mk ⟨_, Subquotient.mem_weightPart_restrictTo _
    (fun h x hx => res_mem_bubbleIdeal hN hn d w h x hx)
    (A := (⟨U', 0⟩ : (bubbleDiagram hN hn d w).Site))
    (T.smul_mem_weightPart (T.dot_mem_piece (v := (y₁ - y₀).1) (y₁ - y₀).2.2))⟩), ?_, ?_⟩
  · rw [ey₀, ey₁]
    refine (totMapLin_totOf _ _ _).trans (Eq.trans ?_ (map_sub _ _ _))
    rw [LinearHom.toHom_app_mk]
    refine congrArg (totOf _ _ 0) ((Submodule.Quotient.eq _).2 ?_)
    show (bubbleVec (fun p : (Fin 2 × Fin N) × Fin 2 × Fin N =>
        (chartRes hN hU.1 ∘ c₀) p.1 * (chartRes hN hU.1 ∘ e₁) p.2) ⬝ᵥ (y₁ - y₀).1) •
        bubbleVec (fun p : (Fin 2 × Fin N) × Fin 2 × Fin N =>
          (chartRes hN hU.1 ∘ e₀) p.1 * (chartRes hN hU.1 ∘ c₁) p.2) - (y₁ - y₀).1 ∈
      (bubblePlaneData hN hn d w i).den U'
    have h0 : diagSum _ (y₁ - y₀).1 = 0 := by
      show diagSum _ (y₁.1 - y₀.1) = 0
      rw [map_sub, hy₀, hy₁, diagSum_res_comp, diagSum_res_comp, h.diagSum_bubbleVec_mul,
        h₁.diagSum_bubbleVec_mul, map_one, map_one, sub_self]
    have hs := h'.sub_mem_bubblePlane_den (hn := hn) (v := (y₁ - y₀).1) (y₁ - y₀).2.1
    rw [h0, zero_smul, sub_zero] at hs
    rw [← neg_sub]
    exact neg_mem (Submodule.mem_sup_left hs)
  · refine (h'.isCyclicBy_bubble.totEquiv_totOf _ _).trans (congrArg _ ?_)
    show bubbleVec _ ⬝ᵥ ((bubbleVec _ ⬝ᵥ (y₁.1 - y₀.1)) • bubbleVec _) = _
    rw [dotProduct_smul, h'.isCyclicBy_bubble.dot_eq_one, smul_eq_mul, mul_one, dotProduct_sub,
      hy₀, hy₁, res_comp_bubbleVec_mul, res_comp_bubbleVec_mul, bubbleVec_mul_dotProduct,
      bubbleVec_mul_dotProduct, h'.dot_eq_zero, zero_mul]
    exact (congrArg (_ - ·) (map_zero _)).trans (sub_zero _)

end IsPlaneBasis

variable (hN hn d w i)

/-- The sequence is exact on sections. -/
theorem exact_totMap_bubble (U : ChartSet (n + 2) × (ChartSet n × ChartSet n)) :
    Function.Injective (totMap U (bubbleTwistToPlane hN hn d w i).toHom) ∧
      Function.Exact (totMap U (bubbleTwistToPlane hN hn d w i).toHom)
        (totMap U (bubblePlaneToStructure hN hn d w i).toHom) := by
  have hS := shortExact_bubbleTwist hN hn d w i
  have : Mono (bubbleTwistToPlane hN hn d w i).toHom := hS.mono_f
  exact ⟨injective_totMap _ (fun A => app_injective _ A) U,
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
      (exact_map_totFunctor U _ hS.exact)⟩

/-- The functions vanishing on the locus kill the middle sheaf. -/
theorem smul_tot_bubblePlane_eq_zero : ∀ U, ∀ b ∈ bubbleIdeal hN hn d w i U,
    ∀ x : Tot (bubblePlaneSheaf hN hn d w i) U, b • x = 0 :=
  fun _ _ hb x => smul_tot_restrictTo_eq_zero _
    (hI := fun h x hx => res_mem_bubbleIdeal hN hn d w h x hx)
    (fun y hy e => coeff_mem_bubbleIdeal hN hn d w y hy e) hb x

/-- **Bases on the two charts**, those of the first restricting to bases on both, with the values
`-t ^ 2` and `-t` where the coordinate of the second chart is `t`. -/
theorem exists_planeBases_two [LinearOrder (Fin (n + 2) → Fin 2)] (V : ChartSet n × ChartSet n)
    {f : Fin 2 → Fin (n + 2) → Fin 2} {v : Fin 2 → ℕ → Fin 2}
    (hfv : ∀ c, f c = fun k : Fin (n + 2) => v c k) {u : ℕ → Fin 2}
    (hv : ∀ c, IsPairInsertion i u (v c)) (hne : v 1 i ≠ v 0 i) :
    let U := fun c : Fin 2 => (twoOpen f V {c}).1
    let U' := (twoOpen f V {0, 1}).1
    let r := chartRes hN (le_twoOpen_left f V).1
    let r' := chartRes hN (le_twoOpen_right f V).1
    ∃ (c₀ e₀ c₁ e₁ : Fin 2 × Fin N → chartOverlap hN (U 0))
      (c₀' e₀' c₁' e₁' : Fin 2 × Fin N → chartOverlap hN (U 1)) (η₀ η₁ η₀' η₁' : ℤ),
      IsPlaneBasis hN d w i (U 0) c₀ e₀ c₁ e₁ η₀ η₁ ∧
      IsPlaneBasis hN d w i (U 1) c₀' e₀' c₁' e₁' η₀' η₁' ∧
      IsPlaneBasis hN d w i U' (r ∘ c₀) (r ∘ e₀) (r ∘ c₁) (r ∘ e₁) η₀ η₁ ∧
      ∀ (A : Type) [CommRing A] [Algebra ℂ A] (χ : chartOverlap hN U' →ₐ[ℂ] A) (t : A),
        IsStepCoord (v 1) (show (i : ℕ) < N by omega) ((chartChain hN U').map χ.toRingHom) t →
          χ ((r ∘ c₀) ⬝ᵥ (r' ∘ e₀')) = t ∧ χ ((r ∘ c₀) ⬝ᵥ (r' ∘ e₁')) = 1 ∧
            χ ((r ∘ e₁) ⬝ᵥ (r' ∘ c₁')) = -t := by
  intro U U' r r'
  obtain ⟨h₀, h₁, -⟩ := isUniversalFor_twoOpen (N := N) hN V hfv
  have F₀ := h₀.1 _ (Finset.mem_singleton_self _)
  have F₁ := h₁.1 _ (Finset.mem_singleton_self _)
  have hmap {U₁ U₂ : ChartSet (n + 2)} (h : U₁ ≤ U₂) {k m : ℕ} {g : Fin m → Fin 2 × Fin N}
      {M : Matrix (Fin 2 × Fin N) (Fin m) (chartOverlap hN U₁)}
      (hM : ((chartChain hN U₁).member k).IsFrameMatrix g M) :
      ((chartChain hN U₂).member k).IsFrameMatrix g (M.map (chartRes hN h)) := by
    rw [← map_chartRes hN h, member_map]
    exact hM.coordMap _
  obtain ⟨M₀, hM₀⟩ := exists_isFrameMatrix_member hN F₀ (k := i) (by omega)
  obtain ⟨M₁, hM₁⟩ := exists_isFrameMatrix_member hN F₀ (k := i + 1) (by omega)
  obtain ⟨M₂, hM₂⟩ := exists_isFrameMatrix_member hN F₀ (k := i + 2) (by omega)
  obtain ⟨M₀', hM₀'⟩ := exists_isFrameMatrix_member hN F₁ (k := i) (by omega)
  obtain ⟨M₁', hM₁'⟩ := exists_isFrameMatrix_member hN F₁ (k := i + 1) (by omega)
  obtain ⟨M₂', hM₂'⟩ := exists_isFrameMatrix_member hN F₁ (k := i + 2) (by omega)
  have hle := (le_twoOpen_left f V).1
  have hle' := (le_twoOpen_right f V).1
  have hc {U₁ : ChartSet (n + 2)} (φ : chartOverlap hN U₁ →ₐ[ℂ] chartOverlap hN U') {m : ℕ}
      (M : Matrix (Fin 2 × Fin N) (Fin m) (chartOverlap hN U₁)) (g : Fin m → Fin 2 × Fin N)
      (q : Fin 2 × Fin N) : φ ∘ frameForm M g q = frameForm (M.map φ) g q :=
    comp_frameForm φ.toRingHom M g q
  refine ⟨_, _, _, _, _, _, _, _, _, _, _, _, isPlaneBasis_of_isFrameMatrix hN d w i hM₀ hM₁ hM₂,
    isPlaneBasis_of_isFrameMatrix hN d w i hM₀' hM₁' hM₂', ?_, fun A _ _ χ t ht => ?_⟩
  · rw [hc, hc]
    exact isPlaneBasis_of_isFrameMatrix hN d w i (hmap hle hM₀) (hmap hle hM₁) (hmap hle hM₂)
  · have hχ {k m : ℕ} {g : Fin m → Fin 2 × Fin N}
        {M : Matrix (Fin 2 × Fin N) (Fin m) (chartOverlap hN U')}
        (hM : ((chartChain hN U').member k).IsFrameMatrix g M) :
        (((chartChain hN U').map χ.toRingHom).member k).IsFrameMatrix g (M.map χ.toRingHom) := by
      rw [member_map]
      exact hM.coordMap _
    obtain ⟨e1, e2, -, e3⟩ := dot_planeBasis (hv 0) (hv 1) hne (by omega) ht
      ((M₀.map r).map χ.toRingHom) (hχ (hmap hle' hM₁')) (hχ (hmap hle hM₂))
      (hχ (hmap hle' hM₂'))
    have hd (x y : Fin 2 × Fin N → chartOverlap hN U') :
        χ (x ⬝ᵥ y) = (χ.toRingHom ∘ x) ⬝ᵥ (χ.toRingHom ∘ y) := χ.toRingHom.map_dotProduct x y
    have hc' {m : ℕ} (M : Matrix (Fin 2 × Fin N) (Fin m) (chartOverlap hN U'))
        (g : Fin m → Fin 2 × Fin N) (q : Fin 2 × Fin N) :
        χ.toRingHom ∘ frameForm M g q = frameForm (M.map χ.toRingHom) g q :=
      comp_frameForm χ.toRingHom M g q
    simp only [hd, hc, hc']
    exact ⟨e1, e2, e3⟩

/-- The criterion of extensions on the locus of a cap composed with its cup. -/
theorem bijective_pairDifference_bubble_extension [LinearOrder (Fin (n + 2) → Fin 2)]
    {V : ChartSet n × ChartSet n} {f : Fin 2 → Fin (n + 2) → Fin 2}
    (hf : IsBubbleWords i V f) {L M : (bubbleDiagram hN hn d w).Modules} (u : L ⟶ M)
    (p : M ⟶ bubbleSheaf hN hn d w i)
    (hu : Function.Injective (totMap (X := bubbleDiagram hN hn d w) (twoOpen f V {0, 1}) u))
    (hex : ∀ t, Function.Exact (totMap (X := bubbleDiagram hN hn d w) (twoOpen f V t) u)
      (totMap (X := bubbleDiagram hN hn d w) (twoOpen f V t) p))
    (hkill : ∀ U, ∀ b ∈ bubbleIdeal hN hn d w i U, ∀ x : Tot M U, b • x = 0)
    (s₀ : Tot M (twoOpen f V {0})) (s₁ : Tot M (twoOpen f V {1}))
    (hs₀ : totStructureEquiv _ (fun h x hx => res_mem_bubbleIdeal hN hn d w h x hx) _
      (fun _ x hx e => coeff_mem_bubbleIdeal hN hn d w x hx e) (totMap _ p s₀) = 1)
    (hs₁ : totStructureEquiv _ (fun h x hx => res_mem_bubbleIdeal hN hn d w h x hx) _
      (fun _ x hx e => coeff_mem_bubbleIdeal hN hn d w x hx e) (totMap _ p s₁) = 1)
    (z : Tot L (twoOpen f V {0, 1}))
    (hz : totMap _ u z =
      totRes M (le_twoOpen_right f V) s₁ - totRes M (le_twoOpen_left f V) s₀)
    (F₀ : Tot L (twoOpen f V {0}) ≃ₗ[(bubbleDiagram hN hn d w).ring (twoOpen f V {0})]
      (bubbleDiagram hN hn d w).ring (twoOpen f V {0}) ⧸
        bubbleIdeal hN hn d w i (twoOpen f V {0}))
    (F₁ : Tot L (twoOpen f V {1}) ≃ₗ[(bubbleDiagram hN hn d w).ring (twoOpen f V {1})]
      (bubbleDiagram hN hn d w).ring (twoOpen f V {1}) ⧸
        bubbleIdeal hN hn d w i (twoOpen f V {1}))
    (F : Tot L (twoOpen f V {0, 1}) ≃ₗ[(bubbleDiagram hN hn d w).ring (twoOpen f V {0, 1})]
      (bubbleDiagram hN hn d w).ring (twoOpen f V {0, 1}) ⧸
        bubbleIdeal hN hn d w i (twoOpen f V {0, 1}))
    {δ l : (bubbleDiagram hN hn d w).ring (twoOpen f V {0, 1})}
    (hδ : F z = Ideal.Quotient.mk _ δ)
    (hE₀ : ∀ x a, F₀ x = Ideal.Quotient.mk _ a → F (totRes L (le_twoOpen_left f V) x) =
      Ideal.Quotient.mk _ ((bubbleDiagram hN hn d w).res (le_twoOpen_left f V) a))
    (hE₁ : ∀ x a, F₁ x = Ideal.Quotient.mk _ a → F (totRes L (le_twoOpen_right f V) x) =
      Ideal.Quotient.mk _ ((bubbleDiagram hN hn d w).res (le_twoOpen_right f V) a * l))
    (hsurj : ∀ y, ∃ t p q, y - (sndRing (chartDiagram hN d w)
          ((chartDiagram hn d w).prod (chartDiagram hn d w)) V _ t * δ +
        ((bubbleDiagram hN hn d w).res (le_twoOpen_right f V) q * l -
          (bubbleDiagram hN hn d w).res (le_twoOpen_left f V) p)) ∈
      bubbleIdeal hN hn d w i (twoOpen f V {0, 1}))
    (hzero : ∀ t p q, sndRing (chartDiagram hN d w)
          ((chartDiagram hn d w).prod (chartDiagram hn d w)) V _ t * δ +
        ((bubbleDiagram hN hn d w).res (le_twoOpen_right f V) q * l -
          (bubbleDiagram hN hn d w).res (le_twoOpen_left f V) p) ∈
        bubbleIdeal hN hn d w i (twoOpen f V {0, 1}) →
      (sndRing (chartDiagram hN d w) ((chartDiagram hn d w).prod (chartDiagram hn d w)) V _ t ∈
          bubbleIdeal hN hn d w i (twoOpen f V {0}) ∧
        sndRing (chartDiagram hN d w) ((chartDiagram hn d w).prod (chartDiagram hn d w)) V _ t ∈
          bubbleIdeal hN hn d w i (twoOpen f V {1})) ∧
      p ∈ bubbleIdeal hN hn d w i (twoOpen f V {0}) ∧
        q ∈ bubbleIdeal hN hn d w i (twoOpen f V {1})) :
    Function.Bijective (FinsetComplex.pairDifference
      ((twoSystem (X := chartDiagram hN d w)
        (Y := (chartDiagram hn d w).prod (chartDiagram hn d w)) f V).obj M) 0 1) :=
  bijective_pairDifference_of_extension u p hu hex hkill s₀ s₁ hs₀ hs₁ z hz F₀ F₁ F hδ hE₀ hE₁
    (exists_res_sub_res_bubbleIdeal hN hn d w i.is_le V hf)
    (exists_sndRing_sub_mem_bubbleIdeal hN hn d w i.is_le V hf) hsurj hzero

/-- The same from bases on the charts. -/
theorem bijective_pairDifference_bubblePlane_of_bases [LinearOrder (Fin (n + 2) → Fin 2)]
    {V : ChartSet n × ChartSet n} {f : Fin 2 → Fin (n + 2) → Fin 2}
    {c₀ e₀ c₁ e₁ : Fin 2 × Fin N → chartOverlap hN (twoOpen f V {0}).1}
    {c₀' e₀' c₁' e₁' : Fin 2 × Fin N → chartOverlap hN (twoOpen f V {1}).1} {η₀ η₁ η₀' η₁' : ℤ}
    (h : IsPlaneBasis hN d w i (twoOpen f V {0}).1 c₀ e₀ c₁ e₁ η₀ η₁)
    (h' : IsPlaneBasis hN d w i (twoOpen f V {1}).1 c₀' e₀' c₁' e₁' η₀' η₁')
    (hf : IsBubbleWords i V f) :
    let r := chartRes hN (le_twoOpen_left f V).1
    let r' := chartRes hN (le_twoOpen_right f V).1
    let δ := (bubbleFst hN hn d w).app (twoOpen f V {0, 1})
      (((r ∘ c₀) ⬝ᵥ (r' ∘ e₁')) * ((r ∘ e₁) ⬝ᵥ (r' ∘ c₁')))
    let l := (bubbleFst hN hn d w).app (twoOpen f V {0, 1})
      (((r ∘ c₀) ⬝ᵥ (r' ∘ e₀')) * ((r ∘ e₁) ⬝ᵥ (r' ∘ c₁')))
    let σ := sndRing (chartDiagram hN d w) ((chartDiagram hn d w).prod (chartDiagram hn d w)) V
    IsPlaneBasis hN d w i (twoOpen f V {0, 1}).1 (r ∘ c₀) (r ∘ e₀) (r ∘ c₁) (r ∘ e₁) η₀ η₁ →
    (∀ y, ∃ t p q, y - (σ _ t * δ + ((bubbleDiagram hN hn d w).res (le_twoOpen_right f V) q * l -
        (bubbleDiagram hN hn d w).res (le_twoOpen_left f V) p)) ∈
      bubbleIdeal hN hn d w i (twoOpen f V {0, 1})) →
    (∀ t p q, σ _ t * δ + ((bubbleDiagram hN hn d w).res (le_twoOpen_right f V) q * l -
          (bubbleDiagram hN hn d w).res (le_twoOpen_left f V) p) ∈
        bubbleIdeal hN hn d w i (twoOpen f V {0, 1}) →
      (σ _ t ∈ bubbleIdeal hN hn d w i (twoOpen f V {0}) ∧
        σ _ t ∈ bubbleIdeal hN hn d w i (twoOpen f V {1})) ∧
      p ∈ bubbleIdeal hN hn d w i (twoOpen f V {0}) ∧
        q ∈ bubbleIdeal hN hn d w i (twoOpen f V {1})) →
    Function.Bijective (FinsetComplex.pairDifference
      ((twoSystem (X := chartDiagram hN d w)
        (Y := (chartDiagram hn d w).prod (chartDiagram hn d w)) f V).obj
          (bubblePlaneSheaf hN hn d w i)) 0 1) := by
  intro r r' δ l σ h'' hsurj hzero
  obtain ⟨z, hz, hzE⟩ := IsPlaneBasis.exists_connectingSection (U := twoOpen f V {0})
    (U₁ := twoOpen f V {1}) (U' := twoOpen f V {0, 1}) (hn := hn) h h'
    (le_twoOpen_left f V) (le_twoOpen_right f V) h''
  have hu := (exact_totMap_bubble hN hn d w i (twoOpen f V {0, 1})).1
  have hex := fun t => (exact_totMap_bubble hN hn d w i (twoOpen f V t)).2
  have hs₀ := IsPlaneBasis.totMap_bubblePlaneToStructure (U := twoOpen f V {0}) (hn := hn) h
  have hs₁ := IsPlaneBasis.totMap_bubblePlaneToStructure (U := twoOpen f V {1}) (hn := hn) h'
  have hE₀ := fun x a => IsPlaneBasis.totEquiv_totRes_bubble_self (U := twoOpen f V {0})
    (U' := twoOpen f V {0, 1}) (hn := hn) h (le_twoOpen_left f V) h'' x (a := a)
  have hE₁ := fun x a => IsPlaneBasis.totEquiv_totRes_bubble (U := twoOpen f V {1})
    (U' := twoOpen f V {0, 1}) (hn := hn) h' h'' (le_twoOpen_right f V) x (a := a)
  exact bijective_pairDifference_bubble_extension hN hn d w i hf _ _ hu hex
    (smul_tot_bubblePlane_eq_zero hN hn d w i) _ _ hs₀ hs₁ z hz
    _ _ _ hzE hE₀ hE₁ hsurj hzero

/-- **The sections of the middle sheaf on both charts are the differences of sections on the
charts, each in one way.** -/
theorem bijective_pairDifference_bubblePlane [LinearOrder (Fin (n + 2) → Fin 2)]
    (V : ChartSet n × ChartSet n) {f : Fin 2 → Fin (n + 2) → Fin 2} (hf : IsBubbleWords i V f) :
    Function.Bijective (FinsetComplex.pairDifference
      ((twoSystem (X := chartDiagram hN d w)
        (Y := (chartDiagram hn d w).prod (chartDiagram hn d w)) f V).obj
          (bubblePlaneSheaf hN hn d w i)) 0 1) := by
  have hf' := hf
  obtain ⟨u, hu, v, hv, hfv⟩ := hf
  have hne : v 1 i ≠ v 0 i := by rw [(hv 0).2, (hv 1).2]; decide
  obtain ⟨c₀, e₀, c₁, e₁, c₀', e₀', c₁', e₁', η₀, η₁, η₀', η₁', h, h', h'', hab⟩ :=
    exists_planeBases_two hN d w i V hfv (u := extendWord u) (fun c => (hv c).1) hne
  have hK := isUniversalFor_twoOpen (N := N) hN V hfv
  obtain ⟨hsurj, hzero⟩ := (equalPairs_chartChain hn V).twistedCharts hN i.is_le
    (u := extendWord u) (Finset.mem_union_left _ (Finset.mem_image_of_mem (wordFrame hn) hu))
    (hv 0).1 (hv 1).1 hne hK.1 hK.2.1 hK.2.2
    (map_chartRes hN (le_twoOpen_left f V).1) (map_chartRes hN (le_twoOpen_right f V).1)
    fun A _ _ χ t ht =>
      have ⟨a, b, c⟩ := hab A χ t ht
      ⟨(map_mul χ _ _).trans ((congrArg₂ (· * ·) a c).trans (mul_neg t t)),
        (map_mul χ _ _).trans ((congrArg₂ (· * ·) b c).trans (one_mul (-t)))⟩
  refine bijective_pairDifference_bubblePlane_of_bases hN hn d w i h h' hf' h'' (fun y => ?_)
    fun t p q hm => hzero t p q ?_
  · obtain ⟨t, p, q, hy⟩ := hsurj y
    refine ⟨t, p, q, ?_⟩
    rw [(res_bubbleDiagram_fst hN hn d w (le_twoOpen_right f V) q : _ = _),
      (res_bubbleDiagram_fst hN hn d w (le_twoOpen_left f V) p : _ = _)]
    exact hy
  · rw [(res_bubbleDiagram_fst hN hn d w (le_twoOpen_right f V) q : _ = _),
      (res_bubbleDiagram_fst hN hn d w (le_twoOpen_left f V) p : _ = _)] at hm
    exact hm

variable [LinearOrder (Fin (n + 2) → Fin 2)]

/-- **The sheaf `O_W ⊗ P ⊗ E_{i+1}^∨` has no derived pushforward.** -/
theorem isZero_pushforwardSnd_bubblePlaneSheaf :
    IsZero ((derivedPushforwardSnd (chartDiagram hN d w)
      ((chartDiagram hn d w).prod (chartDiagram hn d w))).obj
        ((DerivedCategory.singleFunctor _ 0).obj (bubblePlaneSheaf hN hn d w i))) :=
  isZero_pushforwardSnd_single _ fun V q => by
    obtain ⟨f, hf⟩ := exists_isBubbleWords i V
    exact isZero_homology_cech_of_bijective f V
      (isTwoCover_bubbleIdeal hN hn d w i.is_le V hf) _ (isCoherent_bubblePlaneSheaf hN hn d w i)
      (smul_tot_bubblePlane_eq_zero hN hn d w i)
      (bijective_pairDifference_bubblePlane hN hn d w i V hf) q

/-- **The derived pushforward of `O_W ⊗ E_i ⊗ E_{i+1}^∨` is the structure sheaf of the diagonal,
shifted by one.** -/
theorem nonempty_pushforwardSnd_bubbleTwistSheaf_iso :
    Nonempty ((derivedPushforwardSnd (chartDiagram hN d w)
        ((chartDiagram hn d w).prod (chartDiagram hn d w))).obj
          ((DerivedCategory.singleFunctor _ 0).obj (bubbleTwistSheaf hN hn d w i)) ≅
      ((DerivedCategory.singleFunctor _ 0).obj (diagonalSheaf hn d w))⟦(-1 : ℤ)⟧) := by
  obtain ⟨e⟩ := nonempty_pushforwardSnd_bubbleSheaf_iso hN hn d w (i := i) i.is_le
  exact nonempty_obj_single_iso_shift
    (derivedPushforwardSnd (chartDiagram hN d w) ((chartDiagram hn d w).prod (chartDiagram hn d w)))
    (shortExact_bubbleTwist hN hn d w i) (L := bubbleTwistSheaf hN hn d w i)
    (M := bubblePlaneSheaf hN hn d w i) (K := bubbleSheaf hN hn d w i) rfl rfl rfl
    (isZero_pushforwardSnd_bubblePlaneSheaf hN hn d w i) e

end KernelCalculus.CautisKamnitzer

end
