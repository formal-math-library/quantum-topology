import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Action.Evaluation
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Action.TowerGrading

/-!
# Diagrams act on graded modules with their degrees

For a graded tower whose action is a representation, a diagram of degree `n` evaluates at a graded
module to a map that raises degrees by `n`. For the inverse entries this is forced, since they
invert injective homogeneous maps.

## Main definitions

* `Canon.TwoKacMoody.Tower.Grading.pathPiece`: the pieces of the image of a module along a path.

## Main statements

* `Canon.TwoKacMoody.Tower.Grading.isHomogeneous_eval`: evaluation keeps track of degrees.
-/

noncomputable section

open CategoryTheory
open scoped ModuleCat.Algebra

namespace Canon.TwoKacMoody.Tower

open SignedIndex

universe u v z

variable {k : Type z} [CommRing k] {B : Type v} [Ring B] [Algebra k B] {I : Type u} {X : Type*}
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {D : CartanDatum I} {R : RootDatum D X}
  {Q : I → I → MvPolynomial (Fin 2) k} {Y : Type*} {T : Tower k B R.toGeneralized Q Y}

namespace Grading

variable (G : T.Grading) {x : X} {i j : I} {M N L : ModuleCat.{v} B} {P : ℤ → Submodule k M}
  {P' : ℤ → Submodule k N} {P'' : ℤ → Submodule k L}

/-- A map that carries the piece of degree `p` into the piece of degree `p + d`. -/
def IsHomogeneous (P : ℤ → Submodule k M) (P' : ℤ → Submodule k N) (d : ℤ) (f : M ⟶ N) : Prop :=
  ∀ p, ∀ m ∈ P p, f.hom m ∈ P' (p + d)

lemma isHomogeneous_id : IsHomogeneous P P 0 (𝟙 M) := fun p m hm => by
  rw [add_zero]
  exact hm

lemma isHomogeneous_zero (d : ℤ) : IsHomogeneous P P' d (0 : M ⟶ N) := fun p m _ => by
  rw [ModuleCat.hom_zero]
  exact zero_mem _

lemma IsHomogeneous.comp {d d' e : ℤ} {f : M ⟶ N} {g : N ⟶ L} (hf : IsHomogeneous P P' d f)
    (hg : IsHomogeneous P' P'' d' g) (he : d + d' = e) : IsHomogeneous P P'' e (f ≫ g) :=
  fun p m hm => by
    rw [← he, ← add_assoc]
    exact hg _ _ (hf p m hm)

lemma IsHomogeneous.add {d : ℤ} {f g : M ⟶ N} (hf : IsHomogeneous P P' d f)
    (hg : IsHomogeneous P P' d g) : IsHomogeneous P P' d (f + g) := fun p m hm => by
  rw [ModuleCat.hom_add]
  exact add_mem (hf p m hm) (hg p m hm)

lemma IsHomogeneous.smul {d : ℤ} {f : M ⟶ N} (hf : IsHomogeneous P P' d f) (r : k) :
    IsHomogeneous P P' d (r • f) := fun p m hm => by
  rw [ModuleCat.hom_smul]
  exact Submodule.smul_mem _ r (hf p m hm)

/-- The functors keep homogeneous maps. -/
lemma IsHomogeneous.map {d : ℤ} {f : M ⟶ N} (hf : IsHomogeneous P P' d f) (s : SignedIndex I) :
    IsHomogeneous (G.stepPiece s x P) (G.stepPiece s x P') d ((T.action.G s).map f) := by
  cases s with
  | pos i => exact fun p m hm => hf p _ hm
  | neg i =>
    intro p g hg
    refine G.mem_stepPiece_neg.2 fun a b hb => ?_
    show f.hom ((g : T.coindSubgroup i M).1 b) ∈ P' (p + d - coindShift R i x + a)
    rw [show p + d - coindShift R i x + a = p - coindShift R i x + a + d by ring]
    exact hf _ _ (G.mem_stepPiece_neg.1 hg a b hb)

/-- The dot raises degrees by `i · i`. -/
lemma isHomogeneous_dot (h : T.IsGradedModule G x M P) (i : I) :
    IsHomogeneous (G.stepPiece (pos i) x P) (G.stepPiece (pos i) x P) (D.dot i i)
      ((T.action.dot i).app M) := fun p m hm => by
  rw [show p + D.dot i i = D.dot i i + p from add_comm _ _]
  exact h.smul_mem (G.dot_mem i) hm

lemma isHomogeneous_dotPow (h : T.IsGradedModule G x M P) (i : I) (m : ℕ) :
    IsHomogeneous (G.stepPiece (pos i) x P) (G.stepPiece (pos i) x P) (m * D.dot i i)
      ((T.action.dotPow i m).app M) := by
  induction m with
  | zero =>
    rw [Nat.cast_zero, zero_mul]
    exact isHomogeneous_id
  | succ m ih =>
    exact ih.comp (G.isHomogeneous_dot h i) (by push_cast; ring)

/-- The crossing lowers degrees by `i · j`. -/
lemma isHomogeneous_cross (h : T.IsGradedModule G x M P) (i j : I) :
    IsHomogeneous (G.stepPiece (pos i) (x + R.toGeneralized.signedRoot (pos j))
        (G.stepPiece (pos j) x P))
      (G.stepPiece (pos j) (x + R.toGeneralized.signedRoot (pos i)) (G.stepPiece (pos i) x P))
      (-D.dot i j) (T.action.crossApp i j M) := fun p m hm => by
  rw [show p + -D.dot i j = -D.dot i j + p from add_comm _ _]
  show T.cross i j • ((m : T.resSubgroup i ((T.res j).obj M)).1 : T.resSubgroup j M).1 ∈ P _
  exact h.smul_mem (G.cross_mem i j) (G.mem_stepPiece_pos.1 (G.mem_stepPiece_pos.1 hm))

/-- The unit raises degrees by `d i * (1 + ⟨h i, x⟩)`. -/
lemma isHomogeneous_unit (h : T.IsGradedModule G x M P) (i : I) :
    IsHomogeneous P (G.stepPiece (neg i) (x + R.toGeneralized.signedRoot (pos i))
        (G.stepPiece (pos i) x P)) (D.d i * (1 + R.coroot i x)) (T.action.unitApp i M) := by
  intro p m hm
  refine G.mem_stepPiece_neg.2 fun a b hb => ?_
  show (T.e i * b) • m ∈ P (p + _ - coindShift R i _ + a)
  have hc : coindShift R i (x + R.toGeneralized.signedRoot (pos i)) =
      D.d i * (1 + R.coroot i x) := by
    show (D.d i : ℤ) * (R.coroot i (x + R.root i) - 1) = _
    rw [map_add, R.coroot_root, D.a_self]
    ring
  rw [hc, add_sub_cancel_right, add_comm p]
  refine h.smul_mem ?_ hm
  rw [← zero_add a]
  exact G.mul_mem (G.shift_mem i G.one_mem) hb

/-- The counit raises degrees by `d i * (1 - ⟨h i, x⟩)`. -/
lemma isHomogeneous_counit (i : I) :
    IsHomogeneous (G.stepPiece (pos i) (x + R.toGeneralized.signedRoot (neg i))
        (G.stepPiece (neg i) x P)) P (D.d i * (1 - R.coroot i x)) (T.action.counitApp i M) := by
  intro p f hf
  have := G.mem_stepPiece_neg.1 (G.mem_stepPiece_pos.1 hf) 0 (T.e i) (G.shift_mem i G.one_mem)
  rwa [show p - coindShift R i x + 0 = p + D.d i * (1 - R.coroot i x) by
    simp only [coindShift]; ring] at this

/-- The comparison keeps degrees. -/
lemma isHomogeneous_sigma (i j : I) :
    IsHomogeneous (G.stepPiece (pos i) (x + R.toGeneralized.signedRoot (neg j))
        (G.stepPiece (neg j) x P))
      (G.stepPiece (neg j) (x + R.toGeneralized.signedRoot (pos i)) (G.stepPiece (pos i) x P))
      0 (T.action.sigma i j M) := by
  intro p f hf
  refine G.mem_stepPiece_neg.2 fun a q hq => G.mem_stepPiece_pos.2 ?_
  erw [coe_sigma_apply]
  rw [show p + 0 - coindShift R j (x + R.toGeneralized.signedRoot (pos i)) + a =
    p - coindShift R j x + (-D.dot j i + a) by
    show p + 0 - (D.d j : ℤ) * (R.coroot j (x + R.root i) - 1) + a = _
    rw [map_add, R.coroot_root, CartanDatum.dot, coindShift]
    ring]
  exact G.mem_stepPiece_neg.1 (G.mem_stepPiece_pos.1 hf) _ _
    (G.mul_mem (G.cross_mem j i) (G.shift_mem i hq))

/-- The dotted counit. -/
lemma isHomogeneous_dottedCounit [IsNoetherianRing k] (h : T.IsGradedModule G x M P)
    (hA : T.action.IsRepresentation R.toGeneralized Q T.HasWeight) (i : I) (m : ℕ) :
    IsHomogeneous (G.stepPiece (pos i) (x + R.toGeneralized.signedRoot (neg i))
        (G.stepPiece (neg i) x P)) P (D.d i * (2 * m + 1 - R.coroot i x))
      (T.action.dottedCounit i m M) :=
  (G.isHomogeneous_dotPow (G.isGradedModule_step h (fun s => hA.map_weight s h.hasWeight) (neg i))
    i m).comp (G.isHomogeneous_counit i) (by rw [D.dot_self]; ring)

/-- The dotted unit. -/
lemma isHomogeneous_dottedUnit (h : T.IsGradedModule G x M P) (i : I) (m : ℕ) :
    IsHomogeneous P (G.stepPiece (neg i) (x + R.toGeneralized.signedRoot (pos i))
        (G.stepPiece (pos i) x P)) (D.d i * (2 * m + 1 + R.coroot i x))
      (T.action.dottedUnit i m M) :=
  (G.isHomogeneous_unit h i).comp ((G.isHomogeneous_dotPow h i m).map G (neg i))
    (by rw [D.dot_self]; ring)

section inverse

variable [IsNoetherianRing k] (hA : T.action.IsRepresentation R.toGeneralized Q T.HasWeight)
  (h : T.IsGradedModule G x M P)

include hA h

/-- An inverse of `σ` for distinct colours keeps degrees. -/
lemma isHomogeneous_sigmaInv (hij : i ≠ j) :
    IsHomogeneous (G.stepPiece (neg j) (x + R.toGeneralized.signedRoot (pos i))
        (G.stepPiece (pos i) x P))
      (G.stepPiece (pos i) (x + R.toGeneralized.signedRoot (neg j)) (G.stepPiece (neg j) x P))
      0 (T.action.sigmaInv i j M) := by
  intro p g hg
  have := hA.isIso_sigma i j hij h.hasWeight
  rw [Action.sigmaInv, dif_pos this, add_zero]
  have hw : ∀ {M : ModuleCat.{v} B} {x : X}, T.HasWeight M x → ∀ s,
      T.HasWeight ((T.action.G s).obj M) (x + R.toGeneralized.signedRoot s) :=
    fun h s => hA.map_weight s h
  have hP := G.isGradedModule_step (G.isGradedModule_step h (hw h.hasWeight) (neg j))
    (hw (hw h.hasWeight _)) (pos i)
  have hQ := G.isGradedModule_step (G.isGradedModule_step h (hw h.hasWeight) (pos i))
    (hw (hw h.hasWeight _)) (neg j)
  refine Submodule.mem_of_map_mem_of_injective hP.iSup_eq_top hQ.indep
    (f := (T.action.sigma i j M).hom.restrictScalars k)
    ((ConcreteCategory.isIso_iff_bijective _).1 this).1 (d := 0)
    (G.isHomogeneous_sigma i j) ?_
  rw [add_zero]
  show (inv (T.action.sigma i j M) ≫ T.action.sigma i j M).hom g ∈ _
  rw [IsIso.inv_hom_id]
  exact hg

/-- Entries that invert a comparison have the opposite degrees. -/
lemma isHomogeneous_entries (e : T.action.Entries i M)
    (he : Action.IsInverse (R.coroot i x) e) :
    IsHomogeneous (G.stepPiece (neg i) (x + R.toGeneralized.signedRoot (pos i))
        (G.stepPiece (pos i) x P))
      (G.stepPiece (pos i) (x + R.toGeneralized.signedRoot (neg i)) (G.stepPiece (neg i) x P))
      0 e.crossInv ∧
    (∀ m : ℕ, IsHomogeneous P
      (G.stepPiece (pos i) (x + R.toGeneralized.signedRoot (neg i)) (G.stepPiece (neg i) x P))
      (D.d i * (R.coroot i x - 1 - 2 * m)) (e.cupInv m)) ∧
    ∀ m : ℕ, IsHomogeneous (G.stepPiece (neg i) (x + R.toGeneralized.signedRoot (pos i))
        (G.stepPiece (pos i) x P)) P (D.d i * (-R.coroot i x - 1 - 2 * m)) (e.capInv m) := by
  classical
  have hw : ∀ {M : ModuleCat.{v} B} {x : X}, T.HasWeight M x → ∀ s,
      T.HasWeight ((T.action.G s).obj M) (x + R.toGeneralized.signedRoot s) :=
    fun h s => hA.map_weight s h
  have hEF := G.isGradedModule_step (G.isGradedModule_step h (hw h.hasWeight) (neg i))
    (hw (hw h.hasWeight _)) (pos i)
  have hFE := G.isGradedModule_step (G.isGradedModule_step h (hw h.hasWeight) (pos i))
    (hw (hw h.hasWeight _)) (neg i)
  obtain ⟨n, hn⟩ : ∃ n, R.coroot i x = n := ⟨_, rfl⟩
  rw [hn] at he
  let EF := (T.action.G (pos i)).obj ((T.action.G (neg i)).obj M)
  let FE := (T.action.G (neg i)).obj ((T.action.G (pos i)).obj M)
  let L : (EF × (Fin (-n).toNat → M)) →ₗ[k] FE × (Fin n.toNat → M) :=
    LinearMap.coprod
      (((T.action.sigma i i M).hom.restrictScalars k).prod
        (LinearMap.pi fun m => (T.action.dottedCounit i m M).hom.restrictScalars k))
      ((∑ m : Fin (-n).toNat, (T.action.dottedUnit i m M).hom.restrictScalars k ∘ₗ
        LinearMap.proj m).prod 0)
  have hL : ∀ f v, L (f, v) = ((T.action.sigma i i M).hom f +
      ∑ m : Fin (-n).toNat, (T.action.dottedUnit i m M).hom (v m),
      fun m : Fin n.toNat => (T.action.dottedCounit i m M).hom f) := fun f v => by
    ext <;> simp [L]
  have hL₀ : ∀ f, L (f, 0) = ((T.action.sigma i i M).hom f,
      fun m : Fin n.toNat => (T.action.dottedCounit i m M).hom f) := fun f => by
    rw [hL]; simp
  have hinj : Function.Injective L := by
    refine (injective_iff_map_eq_zero _).2 ?_
    rintro ⟨f, v⟩ h0
    rw [hL, Prod.ext_iff] at h0
    obtain ⟨h1, h2⟩ := h0
    have hc : e.crossInv.hom ((T.action.sigma i i M).hom f) = 0 := by
      have := congrArg e.crossInv.hom h1
      rw [map_add, map_sum, Finset.sum_eq_zero, add_zero, Prod.fst_zero, map_zero] at this
      · exact this
      · intro m _
        have := he.unit_crossInv m (by have := m.2; omega)
        exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom this) (v m)
    refine Prod.ext ?_ (funext fun l => ?_)
    · have := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom he.hom_inv) f
      simp only [ModuleCat.hom_add, ModuleCat.hom_sum, ModuleCat.hom_comp, LinearMap.add_apply,
        LinearMap.sum_apply, LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply, hc,
        zero_add] at this
      refine this.symm.trans (Finset.sum_eq_zero fun m hm => ?_)
      have := congrFun h2 ⟨m, Finset.mem_range.1 hm⟩
      simp only [Prod.snd_zero, Pi.zero_apply] at this
      rw [this, map_zero]
    · have := congrArg (e.capInv l).hom h1
      rw [map_add, map_sum, Prod.fst_zero, map_zero] at this
      have hs : (e.capInv l).hom ((T.action.sigma i i M).hom f) = 0 :=
        LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
          (he.sigma_capInv l (by have := l.2; omega))) f
      rw [hs, zero_add, Finset.sum_eq_single l] at this
      · have hd := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
          (he.unit_capInv l l (by have := l.2; omega) (by have := l.2; omega))) (v l)
        rw [if_pos rfl] at hd
        exact hd.symm.trans this
      · intro m _ hm
        have hd := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
          (he.unit_capInv m l (by have := m.2; omega) (by have := l.2; omega))) (v m)
        rw [if_neg (fun e => hm (Fin.ext e))] at hd
        exact hd
      · simp
  let s : Fin (-n).toNat → ℤ := fun m => -(D.d i * (2 * (m : ℕ) + 1 + n))
  let t : Fin n.toNat → ℤ := fun m => D.d i * (2 * (m : ℕ) + 1 - n)
  have hdeg : ∀ p, ∀ z ∈ (G.stepPiece (pos i) (x + R.toGeneralized.signedRoot (neg i))
      (G.stepPiece (neg i) x P) p).prod (Submodule.pi Set.univ fun m => P (p + s m)),
      L z ∈ (G.stepPiece (neg i) (x + R.toGeneralized.signedRoot (pos i))
        (G.stepPiece (pos i) x P) (p + 0)).prod
          (Submodule.pi Set.univ fun m => P (p + 0 + t m)) := by
    rintro p ⟨f, v⟩ ⟨hf, hv⟩
    rw [hL]
    refine ⟨add_mem (G.isHomogeneous_sigma i i p f hf) (sum_mem fun m _ => ?_), fun m _ => ?_⟩
    · have := G.isHomogeneous_dottedUnit h i m (p + s m) (v m) (hv m trivial)
      rwa [hn, show p + s m + D.d i * (2 * (m : ℕ) + 1 + n) = p + 0 by simp [s]] at this
    · have := G.isHomogeneous_dottedCounit h hA i m p f hf
      rwa [hn, ← show p + 0 + t m = p + D.d i * (2 * (m : ℕ) + 1 - n) by simp [t]] at this
  have key : ∀ p z, L z ∈ (G.stepPiece (neg i) (x + R.toGeneralized.signedRoot (pos i))
      (G.stepPiece (pos i) x P) p).prod (Submodule.pi Set.univ fun m => P (p + t m)) →
      z.1 ∈ G.stepPiece (pos i) (x + R.toGeneralized.signedRoot (neg i))
        (G.stepPiece (neg i) x P) p ∧ ∀ m, z.2 m ∈ P (p + s m) := fun p z hz => by
    have := Submodule.mem_of_map_mem_of_injective (f := L) (d := 0)
      (Submodule.iSup_prod_pi_eq_top hEF.iSup_eq_top h.iSup_eq_top s)
      (Submodule.iSupIndep_prod_pi hFE.indep h.indep t) hinj hdeg (p := p) (m := z)
      (by rwa [add_zero])
    exact ⟨this.1, fun m => this.2 m trivial⟩
  have hy : ∀ p y, y ∈ G.stepPiece (neg i) (x + R.toGeneralized.signedRoot (pos i))
      (G.stepPiece (pos i) x P) p → L (e.crossInv.hom y, fun m => (e.capInv m).hom y) ∈
      (G.stepPiece (neg i) (x + R.toGeneralized.signedRoot (pos i))
        (G.stepPiece (pos i) x P) p).prod (Submodule.pi Set.univ fun m => P (p + t m)) := by
    intro p y hy
    rw [hL]
    refine ⟨?_, fun m _ => ?_⟩
    · have := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom he.inv_hom) y
      simp only [ModuleCat.hom_add, ModuleCat.hom_sum, ModuleCat.hom_comp, LinearMap.add_apply,
        LinearMap.sum_apply, LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply,
        Finset.sum_range] at this
      rw [this]
      exact hy
    · have := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
        (he.crossInv_counit m (by have := m.2; omega))) y
      show (T.action.dottedCounit i m M).hom (e.crossInv.hom y) ∈ _
      rw [show (T.action.dottedCounit i m M).hom (e.crossInv.hom y) = 0 from this]
      exact zero_mem _
  refine ⟨fun p y hy' => ?_, fun m q w hw' => ?_, fun m p y hy' => ?_⟩
  · rw [add_zero]
    exact (key p _ (hy p y hy')).1
  · rcases lt_or_ge (m : ℤ) n with hm | hm
    · rw [hn]
      have hm' : m < n.toNat := by omega
      refine (key _ ((e.cupInv m).hom w, 0) ?_).1
      rw [hL₀]
      refine ⟨?_, fun l _ => ?_⟩
      · have := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (he.cupInv_sigma m hm)) w
        show (T.action.sigma i i M).hom ((e.cupInv m).hom w) ∈ _
        rw [show (T.action.sigma i i M).hom ((e.cupInv m).hom w) = 0 from this]
        exact zero_mem _
      · have := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
          (he.cupInv_counit m l hm (by have := l.2; omega))) w
        show (T.action.dottedCounit i l M).hom ((e.cupInv m).hom w) ∈ _
        rw [show (T.action.dottedCounit i l M).hom ((e.cupInv m).hom w) = _ from this]
        split_ifs with hml
        · show w ∈ P (q + (D.d i : ℤ) * (n - 1 - 2 * m) + t l)
          rw [show q + (D.d i : ℤ) * (n - 1 - 2 * m) + t l = q by simp [t, hml]; ring]
          exact hw'
        · exact zero_mem _
    · rw [he.cupInv_outside m hm]
      exact zero_mem _
  · rcases lt_or_ge (m : ℤ) (-n) with hm | hm
    · have := (key p _ (hy p y hy')).2 ⟨m, by omega⟩
      rwa [hn, show p + (D.d i : ℤ) * (-n - 1 - 2 * m) = p + s ⟨m, by omega⟩ by
        simp [s]; ring]
    · rw [he.capInv_outside m hm]
      exact zero_mem _

end inverse

/-- The pieces of the image of a graded module of weight `x` along a path. -/
def pathPiece : ∀ (w : SignedSequence I), X → (ℤ → Submodule k M) →
    ℤ → Submodule k (T.action.pathObj w M : ModuleCat.{v} B)
  | [], _, P => P
  | s :: w, x, P => G.stepPiece s (x + R.toGeneralized.seqWeight w) (pathPiece w x P)

lemma IsHomogeneous.pathMap {d : ℤ} {f : M ⟶ N} (hf : IsHomogeneous P P' d f)
    (w : SignedSequence I) :
    IsHomogeneous (G.pathPiece w x P) (G.pathPiece w x P') d (T.action.pathMap w f) := by
  induction w with
  | nil => exact hf
  | cons s w ih => exact ih.map G s

lemma isHomogeneous_pathObj_append (u v : SignedSequence I) (x : X) (P : ℤ → Submodule k M) :
    IsHomogeneous (G.pathPiece (u ++ v) x P)
        (G.pathPiece u (x + R.toGeneralized.seqWeight v) (G.pathPiece v x P)) 0
        (eqToHom (T.action.pathObj_append u v M)) ∧
      IsHomogeneous (G.pathPiece u (x + R.toGeneralized.seqWeight v) (G.pathPiece v x P))
        (G.pathPiece (u ++ v) x P) 0 (eqToHom (T.action.pathObj_append u v M).symm) := by
  induction u with
  | nil => exact ⟨isHomogeneous_id, isHomogeneous_id⟩
  | cons s u ih =>
    have hx : x + R.toGeneralized.seqWeight (u ++ v) =
        x + R.toGeneralized.seqWeight v + R.toGeneralized.seqWeight u := by
      rw [GeneralizedRootDatum.seqWeight_append]; abel
    have h1 := ih.1.map G (x := x + R.toGeneralized.seqWeight (u ++ v)) s
    have h2 := ih.2.map G (x := x + R.toGeneralized.seqWeight (u ++ v)) s
    rw [eqToHom_map] at h1 h2
    simp only [List.cons_append, pathPiece, ← hx]
    exact ⟨h1, h2⟩

section eval

variable [IsNoetherianRing k] (hA : T.action.IsRepresentation R.toGeneralized Q T.HasWeight)
  (h : T.IsGradedModule G x M P)

include hA h

/-- The pieces along a path form a graded module of the weight it reaches. -/
theorem isGradedModule_pathPiece (w : SignedSequence I) :
    T.IsGradedModule G (x + R.toGeneralized.seqWeight w) (T.action.pathObj w M)
      (G.pathPiece w x P) := by
  induction w with
  | nil =>
    rw [GeneralizedRootDatum.seqWeight_nil, add_zero]
    exact h
  | cons s w ih =>
    rw [GeneralizedRootDatum.seqWeight_cons, add_left_comm, add_comm]
    exact G.isGradedModule_step ih (fun s => hA.map_weight s ih.hasWeight) s

/-- A generator has its degree. -/
lemma isHomogeneous_genApp (g : Generator I) :
    IsHomogeneous (G.pathPiece g.source x P) (G.pathPiece g.target x P) (g.degree R x)
      (T.action.genApp R.toGeneralized x M g) := by
  cases g <;>
    simp only [Generator.source, Generator.target, pathPiece, GeneralizedRootDatum.seqWeight_cons,
      GeneralizedRootDatum.seqWeight_nil, add_zero]
  case dot i => exact G.isHomogeneous_dot h i
  case cross i j => exact G.isHomogeneous_cross h i j
  case unit i => exact G.isHomogeneous_unit h i
  case counit i => exact G.isHomogeneous_counit i
  case crossInv i j =>
    rcases eq_or_ne i j with rfl | hij
    · rw [Action.genApp_crossInv_self]
      exact (G.isHomogeneous_entries hA h _
        (Action.entries_spec (hA.exists_inverse i h.hasWeight))).1
    · rw [Action.genApp_crossInv_of_ne x M hij]
      exact G.isHomogeneous_sigmaInv hA h hij
  case cupInv i m =>
    exact (G.isHomogeneous_entries hA h _
      (Action.entries_spec (hA.exists_inverse i h.hasWeight))).2.1 m
  case capInv i m =>
    exact (G.isHomogeneous_entries hA h _
      (Action.entries_spec (hA.exists_inverse i h.hasWeight))).2.2 m

lemma isHomogeneous_sliceApp (s : (quiver R.toGeneralized (Generator.degree R)).Slice) :
    IsHomogeneous (G.pathPiece s.source x P) (G.pathPiece s.target x P) (s.degree x)
      (T.action.sliceApp R.toGeneralized (Generator.degree R) x M s) := by
  obtain ⟨l, g, r⟩ := s
  have hg := G.isHomogeneous_genApp hA (G.isGradedModule_pathPiece hA h r) g
  have hw : R.toGeneralized.seqWeight (g.target ++ r) = R.toGeneralized.seqWeight (g.source ++ r) :=
    (GeneralizedRootDatum.seqWeight_append _ _ _).trans ((congrArg (· + _)
      (Generator.map_signedRoot_target R.toGeneralized g)).trans
        (GeneralizedRootDatum.seqWeight_append _ _ _).symm)
  have hcast : ∀ {a b : SignedSequence I} (e : a = b), IsHomogeneous (G.pathPiece a x P)
      (G.pathPiece b x P) 0 (eqToHom (congrArg (T.action.pathObj · M) e)) := by
    rintro a b rfl
    exact isHomogeneous_id
  have key : ∀ (c : SignedSequence I),
      IsHomogeneous (G.pathPiece (l ++ c ++ r) x P)
          (G.pathPiece l (x + R.toGeneralized.seqWeight (c ++ r))
            (G.pathPiece c (x + R.toGeneralized.seqWeight r) (G.pathPiece r x P))) 0
          (eqToHom (by simp [Action.pathObj_append])) ∧
        IsHomogeneous (G.pathPiece l (x + R.toGeneralized.seqWeight (c ++ r))
            (G.pathPiece c (x + R.toGeneralized.seqWeight r) (G.pathPiece r x P)))
          (G.pathPiece (l ++ c ++ r) x P) 0 (eqToHom (by simp [Action.pathObj_append])) := by
    intro c
    obtain ⟨h1, h2⟩ := G.isHomogeneous_pathObj_append l (c ++ r) x P
    obtain ⟨h3, h4⟩ := G.isHomogeneous_pathObj_append c r x P
    have h3' := h3.pathMap G (x := x + R.toGeneralized.seqWeight (c ++ r)) l
    have h4' := h4.pathMap G (x := x + R.toGeneralized.seqWeight (c ++ r)) l
    rw [Action.pathMap_eqToHom] at h3' h4'
    have e1 := h1.comp h3' (add_zero 0)
    have e2 := h4'.comp h2 (add_zero 0)
    have e1' := (hcast (List.append_assoc l c r)).comp e1 (add_zero 0)
    have e2' := e2.comp (hcast (List.append_assoc l c r).symm) (add_zero 0)
    simp only [eqToHom_trans] at e1' e2'
    exact ⟨e1', e2'⟩
  exact (key g.source).1.comp ((hg.pathMap G (x := x + R.toGeneralized.seqWeight (g.source ++ r))
    l).comp (by rw [← hw]; exact (key g.target).2) (add_zero _)) (zero_add _)

open scoped Classical in
lemma isHomogeneous_evalList {y : SignedSequence I} :
    ∀ {z : SignedSequence I} (p : List (quiver R.toGeneralized (Generator.degree R)).Slice),
      GradedTwoQuiver.IsDiagram z p y →
      IsHomogeneous (G.pathPiece z x P) (G.pathPiece y x P)
        (GradedTwoQuiver.diagramDegree x p)
        (T.action.evalList R.toGeneralized (Generator.degree R) x M y z p)
  | z, [], hp => by
    cases hp
    rw [Action.evalList, dif_pos rfl]
    exact isHomogeneous_id
  | z, s :: p, hp => by
    obtain ⟨rfl, hp⟩ := hp
    rw [Action.evalList_cons_self]
    exact (G.isHomogeneous_sliceApp hA h s).comp (isHomogeneous_evalList p hp)
      (by simp [GradedTwoQuiver.diagramDegree])

/-- Diagrams of degree `n` evaluate to maps of degree `n`. -/
theorem isHomogeneous_eval {z y : SignedSequence I} {n : ℤ}
    {a : (quiver R.toGeneralized (Generator.degree R)).DiagramAlgebra k}
    (ha : a ∈ (quiver R.toGeneralized (Generator.degree R)).homogeneousDiagrams k x z y n) :
    IsHomogeneous (G.pathPiece z x P) (G.pathPiece y x P) n
      (T.action.eval R.toGeneralized (Generator.degree R) x M z y a) := by
  rw [GradedTwoQuiver.homogeneousDiagrams, MonoidAlgebra.supported_eq_span_single] at ha
  induction ha using Submodule.span_induction with
  | zero => rw [map_zero]; exact isHomogeneous_zero n
  | add a a' _ _ h₁ h₂ => rw [map_add]; exact h₁.add h₂
  | smul c a _ h₁ => rw [map_smul]; exact h₁.smul c
  | mem a ha =>
    obtain ⟨p, ⟨hp, rfl⟩, rfl⟩ := ha
    rw [Action.eval_single_one]
    exact G.isHomogeneous_evalList hA h _ hp

end eval

end Grading

end Canon.TwoKacMoody.Tower

end
