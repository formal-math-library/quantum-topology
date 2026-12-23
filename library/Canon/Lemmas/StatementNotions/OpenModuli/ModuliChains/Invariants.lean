/-
Invariants of surfaces as linear maps on the chains on their moduli spaces.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.Standard
import Canon.Lemmas.StatementNotions.OpenModuli.ModuliChains.EvenPowers
import Canon.Lemmas.StatementNotions.OpenModuli.ModuliChains.Surfaces

/-!
# Invariants of surfaces and chains

An invariant of surfaces is a linear map on the chains on their moduli spaces.  If it does not
change in families, it vanishes on boundaries.  With odd powers of the determinant lines as
coefficients, this holds for surfaces without cohomology relative to their outgoing boundaries, such
as discs with one outgoing boundary.

## Main statements

* `StatementNotions.OpenModuli.SurfaceChains.exists_invariant`
* `StatementNotions.OpenModuli.SurfaceChains.boundary_ne_surfaceChain_of_map`
* `StatementNotions.OpenModuli.SurfaceChains.boundary_ne_surfaceChain_of_even`
-/

open CategoryTheory Simplicial ChainFactorization Function AlgebraicTopology

universe u

noncomputable section

namespace StatementNotions.OpenModuli

open OrientedSimplicialSet OrientedFamily

theorem PairOrientation.isOne_pull_iff {S T : Type u} [TopologicalSpace S] [TopologicalSpace T]
    {A : Set S} {B : Set T} {f : C(S, T)} {h : Set.MapsTo f A B}
    (hf : ∀ i < 2, Bijective (relativeCohomology.map ℤ ℤ i f h)) (o : PairOrientation B) :
    (o.pull f h hf).IsOne ↔ o.IsOne := by
  refine ⟨fun ⟨b, c, H⟩ => ⟨_, _, H⟩, fun ⟨b, c, H⟩ => ⟨b.map (.ofBijective _ (hf 0 two_pos)),
    c.map (.ofBijective _ (hf 1 one_lt_two)), ?_⟩⟩
  rw [← H]
  exact congrArg₂ (o.1 0 0) (Module.Basis.eq_of_apply_eq fun i => i.elim0)
    (Module.Basis.eq_of_apply_eq fun i => i.elim0)

theorem PairOrientation.IsOne.not_neg {S : Type u} [TopologicalSpace S] {A : Set S}
    {o : PairOrientation A} (h : o.IsOne) : ¬ (-o).IsOne := fun ⟨b', c', h'⟩ => by
  obtain ⟨b, c, h⟩ := h
  obtain rfl : b = b' := Module.Basis.eq_of_apply_eq fun i => i.elim0
  obtain rfl : c = c' := Module.Basis.eq_of_apply_eq fun i => i.elim0
  exact absurd ((congrArg Neg.neg h).symm.trans h') (by decide)

variable {L : Type u} {K : Type u} [CommRing K] {d e : ℤ} {α β : OpenBoundary L} {n : ℕ}

theorem SurfaceFamily.isOne_comap_iff {α β : OpenClosedBoundary L} {m n : ℕ}
    (θ : Fin (m + 1) → Fin (n + 1)) {X : SurfaceFamily α β n} (o : X.DetOrientation) :
    PairOrientation.IsOne (DetOrientation.comap θ o) ↔ o.IsOne :=
  PairOrientation.isOne_pull_iff _ _

theorem SurfaceFamily.exists_isOne_of_comap {α β : OpenClosedBoundary L} {m n : ℕ}
    {θ : Fin (m + 1) → Fin (n + 1)} {X : SurfaceFamily α β n} {p : (X.comap θ).DetOrientation}
    (hp : PairOrientation.IsOne p) : ∃ o : X.DetOrientation, PairOrientation.IsOne o :=
  (PairOrientation.exists_pull_eq (bijective_map_of_isQuis (X.isQuis_comapMap θ)) p).elim
    fun o ho => ⟨o, (isOne_comap_iff θ o).1 ((congrArg PairOrientation.IsOne ho).mpr hp)⟩

namespace SurfaceChains

open TwistedSimplex PairOrientation

/-- A function on oriented surfaces as a linear map on chains. -/
theorem exists_functional (s : OrientedFamily α β 0 → K) (hs : ∀ x y, x.cls = y.cls → s x = s y)
    (hneg : ∀ X o, s ⟨X, -o⟩ = ((d.negOnePow : ℤ) : K) * s ⟨X, o⟩) :
    ∃ φ : SurfaceChains (det K d α β) →ₗ[K] K, (∀ x, φ (surfaceChain (ofOriented x)) = s x) ∧
      ((∀ (X : OpenClosedFamily α.1 β.1 1) (o : X.toOpen.DetOrientation),
        s ⟨X.comap (Fin.succAbove 0), o.comap (Fin.succAbove 0)⟩ =
          s ⟨X.comap (Fin.succAbove 1), o.comap (Fin.succAbove 1)⟩) →
            ∀ c, φ (boundary (det K d α β) c) = 0) := by
  let t : ∀ n : ℕ, ((surfaceCategory L).hom α β).simplices _⦋n⦌ → K := fun n =>
    match n with
    | 0 => fun σ => s (cls_surjective σ).choose
    | _ + 1 => fun _ => 0
  have ht : ∀ x : OrientedFamily α β 0, t 0 x.cls = s x := fun x =>
    hs _ _ (cls_surjective x.cls).choose_spec
  let ψ : ((surfaceCategory L).hom α β).Chains K d →ₗ[K] K :=
    OrientedSimplicialSet.lift t (fun n σ => by
    cases n with
    | zero =>
      obtain ⟨x, rfl⟩ := cls_surjective σ
      rw [reverse_cls, ht, ht, hneg, smul_eq_mul]
    | succ n => exact (smul_zero _).symm) fun n σ h => by
    cases n with
    | zero => simp at h
    | succ n => rfl
  have hψ : ∀ {n : ℕ} (x : OrientedFamily α β n),
      ψ (equiv K d α β (surfaceChain (ofOriented x))) = t n x.cls := fun x =>
    (congrArg ψ (toClassChains_ofOriented x)).trans (lift_chain _ _ _ _)
  have hb : ∀ x, equiv K d α β (boundary (det K d α β) x) = _ := equiv_boundary
  refine ⟨ψ ∘ₗ (equiv K d α β).toLinearMap, fun x => (hψ x).trans (ht x), fun hpath c => ?_⟩
  refine LinearMap.congr_fun (f := (ψ ∘ₗ (equiv K d α β).toLinearMap) ∘ₗ boundary (det K d α β))
    (g := 0) (hom_ext_ofOriented fun {n} x => ?_) c
  refine (congrArg ψ ((hb _).trans (congrArg _ (toClassChains_ofOriented x)))).trans ?_
  rw [boundary_chain]
  match n, x with
  | 0, x => exact map_zero _
  | 1, x =>
    have h : ∀ σ, ψ (chain K d σ) = t 0 σ := fun σ => lift_chain _ _ _ σ
    rw [OrientedSimplicialSet.faceSum, map_sum, Fin.sum_univ_two, map_smul, map_smul, h, h, δ_cls,
      δ_cls, ht, ht, hpath x.1 x.2]
    simp
  | n + 2, x =>
    rw [OrientedSimplicialSet.faceSum, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_smul]
    exact smul_eq_zero_of_right _ (lift_chain _ _ _ _)

open Classical in
/-- An invariant of surfaces as a linear map on chains, which gives its values on the surfaces with
the orientations `P`. -/
theorem exists_invariant {P : OrientedFamily α β 0 → Prop}
    (hP : ∀ x y, x.cls = y.cls → (P x ↔ P y)) (hneg : ∀ X o, P ⟨X, o⟩ → ¬ P ⟨X, -o⟩)
    (w : SurfaceFamily α.1 β.1 0 → K) (hw : ∀ {X Y φ}, SurfaceFamily.IsIso X Y φ → w X = w Y) :
    ∃ φ : SurfaceChains (det K d α β) →ₗ[K] K, (∀ {e} (x : TwistedSimplex (det K d α β) 0 e) o r,
        x.line = r • PairOrientation.power K d o → P ⟨x.1, o⟩ →
          φ (surfaceChain x) = r * w x.1.toOpen) ∧
      ((∀ X : OpenClosedFamily α.1 β.1 1,
        w (X.toOpen.comap (Fin.succAbove 0)) = w (X.toOpen.comap (Fin.succAbove 1)) ∧
          ∀ o : X.toOpen.DetOrientation, (P ⟨X.comap (Fin.succAbove 0), o.comap (Fin.succAbove 0)⟩ ↔
            P ⟨X.comap (Fin.succAbove 1), o.comap (Fin.succAbove 1)⟩)) →
        ∀ c, φ (boundary (det K d α β) c) = 0) := by
  let s : OrientedFamily α β 0 → K := fun x =>
    if P x then w x.1.toOpen else
      if P ⟨x.1, -x.2⟩ then ((d.negOnePow : ℤ) : K) * w x.1.toOpen else 0
  have hs : ∀ x y : OrientedFamily α β 0, w x.1.toOpen = w y.1.toOpen → (P x ↔ P y) →
      (P ⟨x.1, -x.2⟩ ↔ P ⟨y.1, -y.2⟩) → s x = s y := fun x y h h' h'' => by
    simp only [s, h, h', h'']
  have hnn : ∀ {X : SurfaceFamily α.1 β.1 0} (o : X.DetOrientation), - -o = o := fun o =>
    Subtype.ext (funext fun m => funext fun n => funext fun b => funext fun c => neg_neg _)
  have hd : ∀ a : K, ((d.negOnePow : ℤ) : K) * (((d.negOnePow : ℤ) : K) * a) = a := fun a => by
    rw [← mul_assoc, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one,
      Int.cast_one, one_mul]
  have h1 : ∀ x y : OrientedFamily α β 0, x.cls = y.cls → s x = s y := fun x y h =>
    hs x y (hw (cls_eq_cls.1 h).choose_spec.1) (hP x y h) (hP _ _ (by
      rw [← reverse_cls x, ← reverse_cls y, h]))
  have h2 : ∀ X o, s ⟨X, -o⟩ = ((d.negOnePow : ℤ) : K) * s ⟨X, o⟩ := fun X o => by
    by_cases h1 : P ⟨X, o⟩
    · simp [s, h1, hneg X o h1, hnn]
    · by_cases h2 : P ⟨X, -o⟩
      · simp only [s, h1, h2, if_true, if_false, hd]
      · simp [s, h1, h2, hnn]
  have h3 := exists_functional s h1 h2
  obtain ⟨φ, hφ, h0⟩ := h3
  refine ⟨φ, fun x o r h hx => ?_, fun H => h0 fun X o =>
    hs _ _ (H X).1 ((H X).2 o) ((H X).2 (-o))⟩
  rw [surfaceChain_eq_smul x h, map_smul, smul_eq_mul]
  exact congrArg (r * ·) ((hφ ⟨x.1, o⟩).trans (if_pos hx))

/-- Surfaces with the generator `1` of their determinant line as orientation. -/
theorem isOne_iff_of_cls_eq (x y : OrientedFamily α β 0) (h : x.cls = y.cls) :
    x.2.IsOne ↔ y.2.IsOne := by
  obtain ⟨φ, -, f, -, h, hf, e⟩ := cls_eq_cls.1 h
  rw [← e]
  exact PairOrientation.isOne_pull_iff hf _

/-- The chain of a surface without cohomology relative to its outgoing boundaries is no boundary. -/
theorem boundary_ne_surfaceChain {x : TwistedSimplex (det K d α β) 0 e} (hx : x.2 ≠ 0)
    {o : x.1.toOpen.DetOrientation} (ho : o.IsOne) (c : SurfaceChains (det K d α β)) :
    boundary (det K d α β) c ≠ surfaceChain x := fun h => by
  obtain ⟨r, hr⟩ := exists_eq_smul_power x.line o
  have H := exists_invariant (K := K) (d := d) (α := α) (β := β) isOne_iff_of_cls_eq
    (fun X o h => h.not_neg) (fun _ => 1) fun _ => rfl
  obtain ⟨φ, hφ, h0⟩ := H
  have h1 := h0 (fun X => ⟨rfl, fun o => (SurfaceFamily.isOne_comap_iff _ o).trans
    (SurfaceFamily.isOne_comap_iff _ o).symm⟩) c
  rw [h, hφ x o r hr ho, mul_one] at h1
  exact ne_zero_of_line_eq hx hr h1

/-- The chain of a disc with at most one outgoing boundary is no boundary. -/
theorem boundary_ne_surfaceChain_of_simplyConnected {x : TwistedSimplex (det K d α β) 0 e}
    [SimplyConnectedSpace x.1.carrier] (hβ : β.1.numOpen ≤ 1) (hx : x.2 ≠ 0)
    (c : SurfaceChains (det K d α β)) : boundary (det K d α β) c ≠ surfaceChain x := fun h => by
  let P : OrientedFamily α β 0 → Prop := fun x =>
    SimplyConnectedSpace x.1.carrier ∧ SurfaceFamily.IsStandard (x.1.toOpen.detEquiv x.2)
  have hP : ∀ x y, x.cls = y.cls → P y → P x := by
    rintro x y h ⟨_, hy⟩
    obtain ⟨φ, hφ, hc⟩ := cls_eq_cls.1 h
    let b : ExtendedSimplex 0 := (ExtendedSimplex.chart 0).symm 0
    exact ⟨((hφ.isSmoothEmbedding.isEmbeddingFamily.isOpenEmbedding b).toHomeomorphOfSurjective
      (hφ.surjective b)).toHomotopyEquiv.simplyConnectedSpace,
        hy.of_carries hφ.isPairIso (SurfaceFamily.isCarried_iff.1 hc)⟩
  have hneg : ∀ X o, P ⟨X, o⟩ → ¬ P ⟨X, -o⟩ := fun X o ⟨_, h⟩ ⟨_, h'⟩ =>
    Orientation.neg_ne (X.toOpen.detEquiv o)
      ((SurfaceFamily.detEquiv_neg o).symm.trans (h'.unique h))
  have hθ : ∀ (θ : Fin 1 → Fin 2) (X : OpenClosedFamily α.1 β.1 1) (o : X.toOpen.DetOrientation),
      P ⟨X.comap θ, o.comap θ⟩ ↔ SimplyConnectedSpace X.carrier ∧
        SurfaceFamily.IsStandard (X.toOpen.detEquiv o) := fun θ X o => and_congr_right fun hX => by
    have : SimplyConnectedSpace X.carrier := hX
    rw [← SurfaceFamily.isStandard_comapOrientation_iff θ, ← SurfaceFamily.detEquiv_comap]
    rfl
  obtain ⟨o, ho⟩ := SurfaceFamily.exists_isStandard (X := x.1.toOpen) hβ
  obtain ⟨r, hr⟩ := exists_eq_smul_power x.line o.toPair
  have H := exists_invariant (K := K) (d := d) (P := P) (fun x y h => ⟨hP y x h.symm, hP x y h⟩)
    hneg (fun _ => 1) fun _ => rfl
  obtain ⟨φ, hφ, h0⟩ := H
  have h1 := h0 (fun X => ⟨rfl, fun o => (hθ _ X o).trans (hθ _ X o).symm⟩) c
  rw [h, hφ x _ r hr ⟨‹_›, by rwa [SurfaceFamily.detEquiv_toPair]⟩, mul_one] at h1
  exact ne_zero_of_line_eq hx hr h1

/-- If pullbacks respect a linear map on sections and it does not vanish on the section of a
surface, the chain of the surface is no boundary. -/
theorem boundary_ne_surfaceChain_of_map {α β : OpenClosedBoundary L} {E : LocalSystem K α β}
    {v : ∀ (X : ModuliSimplex α β) (e : ℤ), E.1.obj (.op X) e →ₗ[K] K}
    (hv : ∀ {X Y : ModuliSimplex α β} (f : X ⟶ Y) (e : ℤ) (s : E.1.obj (.op Y) e),
      v X e (E.1.map f.op e s) = v Y e s)
    {x : TwistedSimplex E 0 e} (hx : v _ _ x.2 ≠ 0) (c : SurfaceChains E) :
    boundary E c ≠ surfaceChain x := fun h => by
  let f : (Σ n e, TwistedSimplex E n e) → K := fun x => if x.1 = 0 then v _ _ x.2.2.2 else 0
  let φ : SurfaceChains E →ₗ[K] K := lift f (Submodule.span_le.2 (by
    rintro _ ((⟨n, e, x, y, ⟨g, -, h⟩, rfl⟩ | ⟨n, e, i, x, rfl⟩) | ⟨n, e, X, s, t, r, rfl⟩)
    · simp [f, ← h, hv]
    · simp [f]
    · by_cases h : n = 0 <;> simp [f, h]))
  have hφ : φ ∘ₗ boundary E = 0 := hom_ext fun {n e} x => by
    rw [LinearMap.comp_apply, boundary_surfaceChain]
    match n, x with
    | 0, x => exact map_zero φ
    | 1, x =>
      have h : ∀ θ : Fin 1 → Fin 2, φ (surfaceChain (x.comap θ)) = v _ _ x.2 :=
        fun θ => (lift_surfaceChain _ _).trans (hv _ _ _)
      rw [faceSum, Fin.sum_univ_two, map_add, map_smul, map_smul, h, h]
      simp
    | n + 2, x =>
      rw [faceSum, map_sum]
      exact Finset.sum_eq_zero fun i _ => by
        rw [map_smul]
        exact smul_eq_zero_of_right _ (lift_surfaceChain _ _)
  exact hx ((lift_surfaceChain _ x).symm.trans ((congrArg φ h).symm.trans
    (LinearMap.congr_fun hφ c)))

/-- With even powers as coefficients, the chain of a surface is no boundary. -/
theorem boundary_ne_surfaceChain_of_even (hd : Even d) {x : TwistedSimplex (det K d α β) 0 e}
    (hx : x.2 ≠ 0) (c : SurfaceChains (det K d α β)) :
    boundary (det K d α β) c ≠ surfaceChain x :=
  let ⟨_, hv, hv0⟩ := exists_trivialisation K hd α.1 β.1
  boundary_ne_surfaceChain_of_map hv (mt (hv0 _ _ _) hx) c

/-- An invariant of surfaces as a linear map on chains, which gives its values on the pullbacks of
families without cohomology relative to their outgoing boundaries. -/
theorem exists_invariant_of_isOne (w : SurfaceFamily α.1 β.1 0 → K)
    (hw : ∀ {X Y φ}, SurfaceFamily.IsIso X Y φ → w X = w Y) :
    ∃ φ : SurfaceChains (det K d α β) →ₗ[K] K, ∀ (x : TwistedSimplex (det K d α β) n e)
      {o : x.1.toOpen.DetOrientation} {r : K}, x.line = r • o.power K d → o.IsOne →
        ∀ θ : Fin (0 + 1) → Fin (n + 1),
          φ (surfaceChain (x.comap θ)) = r * w (x.1.toOpen.comap θ) := by
  have H := exists_invariant (K := K) (d := d) (α := α) (β := β) isOne_iff_of_cls_eq
    (fun X o h => h.not_neg) w hw
  exact H.imp fun φ hφ x o r h ho θ => hφ.1 (x.comap θ) _ r (line_comap θ h)
    ((SurfaceFamily.isOne_comap_iff θ o).2 ho)

/-- Longer strips are not the identity. -/
theorem surfaceChain_ne_strips [Nontrivial K] {x : TwistedSimplex (det K d α α) 1 0}
    (h : (x.comap (Fin.succAbove 1)).IsStrip (.refl α.1))
    (h' : (x.comap (Fin.succAbove 0)).1.toOpen.IsLongStrip) (k : Fin α.1.numOpen) :
    surfaceChain (x.comap (Fin.succAbove 0)) ≠ strips K d (.refl α.1) := fun he => by
  classical
  refine (SurfaceFamily.exists_isOne_of_comap (X := x.1.toOpen) (θ := Fin.succAbove 1)
    (Orientation.isOne_toPair.2 h.toOpen.isOne_one)).elim fun o ho => ?_
  obtain ⟨r, hr⟩ := exists_eq_smul_power x.line o
  have H := exists_invariant_of_isOne (K := K) (d := d) (e := 0) (n := 1) (α := α) (β := α)
    (fun Y => if ∀ k b z, Y.outgoing k b z = Y.incoming k b z then 1 else 0) fun {Y Y' ψ} h => by
      have hi : ∀ b, Function.Injective (ψ b) := h.isSmoothEmbedding.isEmbeddingFamily.injective
      simp only [← h.incoming, ← h.outgoing, (hi _).eq_iff]
  obtain ⟨φ, hφ⟩ := H
  have e1 := (hφ x hr ho (Fin.succAbove 1)).trans
    (congrArg _ (if_pos fun k b z => h.toOpen.1 k b z))
  have e0 := (hφ x hr ho (Fin.succAbove 0)).trans (congrArg _ (if_neg fun H => by
    obtain ⟨z⟩ : Nonempty halfAnnulus := inferInstance
    have h5 := congrArg norm ((h' k k ((ExtendedSimplex.chart 0).symm 0) z z).1 (H k _ z).symm).2
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)] at h5
    linarith [z.2.1]))
  rw [he, ← surfaceChain_eq_strips h, e1, mul_one, mul_zero] at e0
  exact ne_zero_of_line_eq h.ne_zero (line_comap (m := 0) (Fin.succAbove 1) hr) e0

/-- Strips that identify the boundaries differently are different. -/
theorem strips_ne_strips [Nontrivial K] {e e' : BoundaryIso α.1 β.1} {k : Fin α.1.numOpen}
    (h : e.intervals k ≠ e'.intervals k) : strips K d e ≠ strips K d e' := fun he => by
  classical
  obtain ⟨x, hx⟩ := exists_isStrip K d 0 e
  obtain ⟨y, hy⟩ := exists_isStrip K d 0 e'
  have H := exists_invariant (K := K) (d := d) (α := α) (β := β) isOne_iff_of_cls_eq
    (fun X o h => h.not_neg)
    (fun Y => if ∀ b z, Y.outgoing (e.intervals k) b z = Y.incoming k b z then 1 else 0)
    fun {Y Y' ψ} h => by
      have hi : ∀ b, Function.Injective (ψ b) := h.isSmoothEmbedding.isEmbeddingFamily.injective
      simp only [← h.incoming, ← h.outgoing, (hi _).eq_iff]
  obtain ⟨φ, hφ, -⟩ := H
  obtain ⟨r, hr⟩ := exists_eq_smul_power x.line hx.toOpen.one.toPair
  obtain ⟨s, hs⟩ := exists_eq_smul_power y.line hy.toOpen.one.toPair
  have h1 := hφ x _ r hr (Orientation.isOne_toPair.2 hx.toOpen.isOne_one)
  have h2 := hφ y _ s hs (Orientation.isOne_toPair.2 hy.toOpen.isOne_one)
  rw [if_pos fun b z => hx.toOpen.1 k b z, mul_one, surfaceChain_eq_strips hx, he] at h1
  rw [if_neg, mul_zero, surfaceChain_eq_strips hy, h1] at h2
  · exact ne_zero_of_line_eq hx.ne_zero hr h2
  · intro H
    obtain ⟨z⟩ : Nonempty halfAnnulus := inferInstance
    let b := (ExtendedSimplex.chart 0).symm 0
    exact y.1.toOpen.outgoing_ne _ _ h b z z ((H b z).trans (hy.toOpen.1 k b z).symm)

end SurfaceChains

end StatementNotions.OpenModuli
