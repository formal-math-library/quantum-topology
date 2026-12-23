import Canon.Lemmas.StatementNotions.Supercohomology.BoundaryMaps
import Canon.Lemmas.StatementNotions.Supercohomology.FreeSuperspace
import Canon.StatementNotions.Supercohomology

/-!
# Supercohomology of free superspaces over spheres

The supercohomology of the free superspace `Bℤ/2 × K` in degree four consists of the homotopy
classes of maps from the simplicial set `K` to `Σ⁴SH`.  For the boundary of a simplex it is a
homotopy group of `Σ⁴SH`: every class is that of a map that vanishes on all faces but one, and the
class is zero if and only if the remaining face fills to a simplex.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherFusion
  HigherCat

namespace StatementNotions

open Supercocycle Supersimplex

/-- Addition of homotopy classes by sums of cocycles. -/
theorem mk_add_mk {X : Superspace.{0}}
    (f g : (Superspace.mapSpace X supercohomologySpace) _⦋0⦌) :
    (SSet.π₀.mk f + SSet.π₀.mk g : SSet.π₀ (Superspace.mapSpace X supercohomologySpace)) =
      SSet.π₀.mk (mapSum f g) :=
  (congrArg (SSet.π₀.mk f + ·) (mk_matched f g).symm).trans
    ((existsUnique_addCommGroup X).choose_spec.1 _ _ _ fun _ _ _ =>
      isStack_iff.2 ⟨parity_withParity _ _, rfl⟩)

section Classes

variable {K : SSet.{0}}

/-- The sum of two maps to the superspace of supercohomology. -/
noncomputable def addMap (f g : K ⟶ supercohomologySpace.X) : K ⟶ supercohomologySpace.X where
  app n := ↾fun k => sum (f.app n k) (g.app n k)
  naturality n m θ := by
    ext k
    exact congrArg₂ sum (NatTrans.naturality_apply f θ k) (NatTrans.naturality_apply g θ k)

/-- The inverse of a map to the superspace of supercohomology. -/
noncomputable def inverseMap (f : K ⟶ supercohomologySpace.X) : K ⟶ supercohomologySpace.X where
  app n := ↾fun k => inverse (f.app n k)
  naturality n m θ := by
    ext k
    exact congrArg inverse (NatTrans.naturality_apply f θ k)

/-- The class in the supercohomology of the free superspace of a map of simplicial sets. -/
noncomputable def freeClass (f : K ⟶ supercohomologySpace.X) :
    supercohomologyFour.obj (op (freeSuperspace K)) :=
  (freeSpace K).classEquiv (.mk f)

theorem freeClass_surjective : Function.Surjective (freeClass (K := K)) :=
  (freeSpace K).classEquiv.surjective.comp HomotopyClass.mk_surjective

theorem freeClass_addMap (f g : K ⟶ supercohomologySpace.X) :
    freeClass (addMap f g) = freeClass f + freeClass g := by
  refine Eq.trans ?_ (mk_add_mk _ _).symm
  refine congrArg SSet.π₀.mk (map_ext fun p => ?_)
  exact (sum_translate _ _ _).symm

theorem sum_zeroWith {ι : Type} (x : Supersimplex ι) (γ : ι → ι → ZMod 2) :
    sum x (zeroWith γ) = x :=
  (stack_congr (x := x) (withParity_zeroWith _ γ) rfl).trans (stack_zero _)

theorem sum_zero_zero (ι : Type) : sum (zero ι) (zero ι) = zero ι := sum_zeroWith (zero ι) 0

theorem freeClass_const : freeClass (SSet.const base : K ⟶ supercohomologySpace.X) = 0 := by
  have h : addMap (SSet.const base : K ⟶ supercohomologySpace.X) (SSet.const base) =
      SSet.const base := by
    ext n k
    exact sum_zero_zero _
  exact add_eq_left.1 ((freeClass_addMap _ _).symm.trans (congrArg freeClass h))

theorem sum_inverse {ι : Type} (x : Supersimplex ι) : sum x (inverse x) = zeroWith x.parity :=
  (sum_eq_stack x (inverse x) rfl).trans (stack_inverse x)

end Classes

/-- A map on the boundary of a simplex has the zero class exactly when it extends to the
simplex. -/
theorem freeClass_eq_zero_iff {n : ℕ} {f : (∂Δ[n] : SSet.{0}) ⟶ supercohomologySpace.X} :
    freeClass f = 0 ↔ ∃ τ : Δ[n] ⟶ supercohomologySpace.X, ∂Δ[n].ι ≫ τ = f :=
  (Eq.congr_right freeClass_const.symm).trans
    ((freeSpace _).classEquiv.apply_eq_iff_eq.trans mk_eq_mk_const_iff)

/-- Every class on the boundary of a simplex is that of a map that vanishes on all faces but one. -/
theorem exists_freeClass_eq {n : ℕ}
    (c : supercohomologyFour.obj (op (freeSuperspace (∂Δ[n + 1] : SSet.{0})))) :
    ∃ f : (∂Δ[n + 1] : SSet.{0}) ⟶ supercohomologySpace.X, freeClass f = c ∧
      IsPointed (simplexCocycle (SSet.boundary.ι 0 ≫ f)) ∧
      ∀ j : Fin (n + 1), simplexCocycle (SSet.boundary.ι j.succ ≫ f) = zero (Fin (n + 1)) := by
  obtain ⟨f, rfl⟩ := freeClass_surjective c
  have hle : Λ[n + 1, 0] ≤ ∂Δ[n + 1] := fun _ x hx h =>
    hx ((congrArg (· ∪ {0}) h.range_eq).trans (Set.univ_union _))
  obtain ⟨τ, hτ⟩ := SSet.KanComplex.hornFilling
    (SSet.Subcomplex.homOfLE hle ≫ addMap (SSet.const base) f)
  let d := addMap (addMap (SSet.const base) f) (∂Δ[n + 1].ι ≫ inverseMap τ)
  have hd (j : Fin (n + 1)) : simplexCocycle (SSet.boundary.ι j.succ ≫ d) = zero (Fin (n + 1)) := by
    have h : SSet.boundary.ι j.succ ≫ addMap (SSet.const base) f = SSet.stdSimplex.δ j.succ ≫ τ :=
      (congrArg (SSet.horn.ι 0 j.succ (Fin.succ_ne_zero j) ≫ ·) hτ).trans
        (SSet.horn.ι_ι_assoc _ _ _ _)
    exact (congrArg (fun g => sum _ (inverse (simplexCocycle g))) h.symm).trans
      (sum_inverse (simplexCocycle (SSet.boundary.ι j.succ ≫ addMap (SSet.const base) f)))
  refine ⟨d, ?_, ?_, hd⟩
  · rw [freeClass_addMap, freeClass_addMap, freeClass_const, zero_add,
      freeClass_eq_zero_iff.2 ⟨_, rfl⟩, add_zero]
  · intro m v hv
    obtain _ | n := n
    · obtain ⟨j, hj⟩ := hv
      obtain _ | m := m
      · ext a <;> exact a.elim0
      · exact (hj 0 (by omega)).elim
    · obtain ⟨k, w, rfl⟩ := exists_face_boundary hv
      exact congrArg (pullback w) ((pullback_face_eq d fun a => by simp).trans
        (congrArg (pullback (Fin.succAbove 0)) (hd k)))

/-- The faces of the boundary of a simplex that vanish except for a given one. -/
def firstFace {n : ℕ} (x : Supersimplex (Fin (n + 1))) :
    Fin (n + 2) → Supersimplex (Fin (n + 1)) :=
  Fin.cons x fun _ => zero (Fin (n + 1))

theorem isPointed_firstFace {n : ℕ} {x : Supersimplex (Fin (n + 1))} (hx : IsPointed x)
    (j : Fin (n + 2)) : IsPointed (firstFace x j) := by
  obtain rfl | ⟨j, rfl⟩ := j.eq_zero_or_eq_succ
  exacts [hx, fun _ _ => rfl]

/-- A value of pointed simplices that is additive and detects fillings computes the supercohomology
of the free superspace over a sphere. -/
theorem nonempty_addEquiv_sphere {n : ℕ} {A : Type} [AddCommGroup A]
    {e : Supersimplex (Fin (n + 1)) → A} (hs : ∀ a, ∃ x, IsPointed x ∧ e x = a)
    (hadd : ∀ {x y}, IsPointed x → IsPointed y → IsPointed (sum x y) ∧ e (sum x y) = e x + e y)
    (hfill : ∀ {x}, IsPointed x → (e x = 0 ↔
      ∃ z : Supersimplex (Fin (n + 2)), ∀ j, pullback j.succAbove z = firstFace x j)) :
    Nonempty (supercohomologyFour.obj (op (freeSuperspace (∂Δ[n + 1] : SSet.{0}))) ≃+ A) := by
  have hext {f g : (∂Δ[n + 1] : SSet.{0}) ⟶ supercohomologySpace.X}
      (h : ∀ j, simplexCocycle (SSet.boundary.ι j ≫ f) = simplexCocycle (SSet.boundary.ι j ≫ g)) :
      f = g := SSet.boundary.hom_ext fun j => SSet.yonedaEquiv.injective (h j)
  choose f hf using fun x : {x : Supersimplex (Fin (n + 1)) // IsPointed x} =>
    exists_boundaryMap (isPointed_firstFace x.2)
  choose s hs hs' using hs
  have hφ (x y) : freeClass (f ⟨sum x.1 y.1, (hadd x.2 y.2).1⟩) =
      freeClass (f x) + freeClass (f y) := by
    rw [← freeClass_addMap]
    refine congrArg freeClass (hext fun j => (hf _ j).trans ?_)
    refine Eq.trans ?_ (congrArg₂ sum (hf x j) (hf y j)).symm
    exact Fin.cases rfl (fun _ => (sum_zero_zero _).symm) j
  have hφ0 (x) : freeClass (f x) = 0 ↔ e x.1 = 0 := by
    rw [freeClass_eq_zero_iff, hfill x.2]
    constructor
    · rintro ⟨τ, hτ⟩
      refine ⟨simplexCocycle τ, fun j => ?_⟩
      rw [← simplexCocycle_delta, ← hf x j, ← hτ]
      rfl
    · rintro ⟨z, hz⟩
      refine ⟨SSet.yonedaEquiv.symm z, hext fun j => ?_⟩
      refine (congrArg simplexCocycle (SSet.boundary.ι_ι_assoc j _)).trans
        ((simplexCocycle_delta _ j).trans ?_)
      rw [hf x j, ← hz j]
      exact congrArg _ (Equiv.apply_symm_apply _ _)
  have key {x y} (h : e x.1 = e y.1) : freeClass (f x) = freeClass (f y) := by
    let z : {x : Supersimplex (Fin (n + 1)) // IsPointed x} := ⟨s (-e y.1), hs _⟩
    have h1 (w) (hw : e w.1 = e y.1) : freeClass (f w) + freeClass (f z) = 0 := by
      rw [← hφ, hφ0, (hadd w.2 z.2).2, hs', hw, add_neg_cancel]
    exact add_right_cancel ((h1 x h).trans (h1 y rfl).symm)
  let ψ : A →+ supercohomologyFour.obj (op (freeSuperspace (∂Δ[n + 1] : SSet.{0}))) :=
    AddMonoidHom.mk' (fun a => freeClass (f ⟨s a, hs a⟩)) fun a b => by
      rw [← hφ]
      exact key ((hs' _).trans (((hadd (hs a) (hs b)).2.trans
        (congrArg₂ (· + ·) (hs' a) (hs' b))).symm))
  refine ⟨.symm (.ofBijective ψ ⟨(injective_iff_map_eq_zero ψ).2 fun a ha => ?_, fun c => ?_⟩)⟩
  · exact (hs' a).symm.trans ((hφ0 _).1 ha)
  · obtain ⟨g, rfl, h1, h2⟩ := exists_freeClass_eq c
    refine ⟨e (simplexCocycle (SSet.boundary.ι 0 ≫ g)), ?_⟩
    refine (key (y := ⟨_, h1⟩) (hs' _)).trans (congrArg freeClass (hext fun j => ?_))
    exact (hf _ j).trans (Fin.cases rfl (fun j => (h2 j).symm) j)

/-- A tuple with fewer entries than the simplex has vertices lies in the boundary. -/
theorem inBoundary_of_lt {m n : ℕ} (h : m < n) (v : Fin m → Fin n) : Cochain.InBoundary v := by
  by_contra! hv
  have h' : Function.Surjective v := fun j => by
    by_contra! hj
    exact hv ⟨j, hj⟩
  exact absurd (by simpa using Fintype.card_le_of_surjective v h') (Nat.not_le.2 h)

section Pointed

variable {n : ℕ} {x y : Supersimplex (Fin n)}

theorem isPointed_sum (hx : IsPointed x) (hy : IsPointed y) : IsPointed (sum x y) := fun v hv =>
  (congrArg₂ sum (hx v hv) (hy v hv)).trans (sum_zero_zero _)

theorem parity_of_isPointed (hn : 2 < n) (hx : IsPointed x) : x.parity = 0 :=
  funext fun a => funext fun b =>
    congrArg (fun y => y.parity 0 1) (hx ![a, b] (inBoundary_of_lt hn _))

theorem majorana_of_isPointed (hn : 3 < n) (hx : IsPointed x) : x.majorana = 0 :=
  funext fun a => funext fun b => funext fun c =>
    congrArg (fun y => y.majorana 0 1 2) (hx ![a, b, c] (inBoundary_of_lt hn _))

theorem fermion_of_isPointed (hn : 4 < n) (hx : IsPointed x) : x.fermion = 0 :=
  funext fun a => funext fun b => funext fun c => funext fun d =>
    congrArg (fun y => y.fermion 0 1 2 3) (hx ![a, b, c, d] (inBoundary_of_lt hn _))

theorem fermion_sum (hn : 3 < n) (hx : IsPointed x) (hy : IsPointed y) (a b c d : Fin n) :
    (sum x y).fermion a b c d = x.fermion a b c d + y.fermion a b c d := by
  rw [sum_eq_stack x y ((parity_of_isPointed (by omega) hy).trans
    (parity_of_isPointed (by omega) hx).symm)]
  simp [stack, cupOne, majorana_of_isPointed hn hx]

theorem phase_sum (hn : 4 < n) (hx : IsPointed x) (hy : IsPointed y) (a b c d e : Fin n) :
    (sum x y).phase a b c d e = x.phase a b c d e * y.phase a b c d e := by
  rw [sum_eq_stack x y ((parity_of_isPointed (by omega) hy).trans
    (parity_of_isPointed (by omega) hx).symm)]
  simp [stack, majorana_of_isPointed (by omega) hx, majorana_of_isPointed (by omega) hy,
    fermion_of_isPointed hn hx, fermion_of_isPointed hn hy, cupOne, stackRoot, stackExponent,
    stackSign, cross, lift, root]

end Pointed

theorem faceSum_firstFace {n : ℕ} {A : Type} [AddCommGroup A] {e : Supersimplex (Fin (n + 1)) → A}
    (he : e (zero _) = 0) (x : Supersimplex (Fin (n + 1))) : faceSum e (firstFace x) = e x := by
  rw [faceSum, Fin.sum_univ_succ, firstFace]
  simp [he]

/-- The supercohomology of the free superspace over the 2-sphere. -/
theorem nonempty_addEquiv_sphere_two :
    Nonempty (supercohomologyFour.obj (op (freeSuperspace (∂Δ[3] : SSet.{0}))) ≃+ ZMod 2) :=
  nonempty_addEquiv_sphere (e := fun x => x.majorana 0 1 2) exists_isPointed_majorana
    (fun hx hy => ⟨isPointed_sum hx hy, rfl⟩) fun {x} hx => by
      rw [← faceSum_firstFace (e := fun y => y.majorana 0 1 2) rfl x]
      refine ⟨fun h => exists_filling (isPointed_firstFace hx) (fun _ => h) (by omega) (by omega),
        fun ⟨z, hz⟩ => ?_⟩
      exact (congrArg _ (funext fun j => (hz j).symm)).trans (faceSum_majorana z)

/-- The supercohomology of the free superspace over the 3-sphere. -/
theorem nonempty_addEquiv_sphere_three :
    Nonempty (supercohomologyFour.obj (op (freeSuperspace (∂Δ[4] : SSet.{0}))) ≃+ ZMod 2) :=
  nonempty_addEquiv_sphere (e := fun x => x.fermion 0 1 2 3) exists_isPointed_fermion
    (fun hx hy => ⟨isPointed_sum hx hy, fermion_sum (by omega) hx hy _ _ _ _⟩) fun {x} hx => by
      rw [← faceSum_firstFace (e := fun y => y.fermion 0 1 2 3) rfl x]
      refine ⟨fun h => exists_filling (isPointed_firstFace hx) (by omega) (fun _ => h) (by omega),
        fun ⟨z, hz⟩ => ?_⟩
      refine (congrArg _ (funext fun j => (hz j).symm)).trans (faceSum_fermion fun j => ?_)
      exact (hz j).symm ▸ isPointed_firstFace hx j

/-- The supercohomology of the free superspace over the 4-sphere. -/
theorem nonempty_addEquiv_sphere_four :
    Nonempty (supercohomologyFour.obj (op (freeSuperspace (∂Δ[5] : SSet.{0}))) ≃+ Additive ℂˣ) :=
  nonempty_addEquiv_sphere (e := fun x => .ofMul (x.phase 0 1 2 3 4)) exists_isPointed_phase
    (fun hx hy => ⟨isPointed_sum hx hy, phase_sum (by omega) hx hy _ _ _ _ _⟩) fun {x} hx => by
      rw [← faceSum_firstFace (e := fun y => Additive.ofMul (y.phase 0 1 2 3 4)) rfl x]
      refine ⟨fun h => exists_filling (isPointed_firstFace hx) (by omega) (by omega) (fun _ => h),
        fun ⟨z, hz⟩ => ?_⟩
      refine (congrArg _ (funext fun j => (hz j).symm)).trans (faceSum_phase fun j => ?_)
      exact (hz j).symm ▸ isPointed_firstFace hx j

/-- The supercohomology of the free superspace over any other sphere is trivial. -/
theorem subsingleton_sphere {n : ℕ} (h2 : n ≠ 2) (h3 : n ≠ 3) (h4 : n ≠ 4) :
    Subsingleton (supercohomologyFour.obj (op (freeSuperspace (∂Δ[n + 1] : SSet.{0})))) := by
  obtain ⟨e⟩ := nonempty_addEquiv_sphere (n := n) (A := Fin 1) (e := fun _ => 0)
    (fun _ => ⟨zero _, fun _ _ => rfl, Subsingleton.elim _ _⟩)
    (fun hx hy => ⟨isPointed_sum hx hy, rfl⟩) fun hx => iff_of_true rfl
      (exists_filling (isPointed_firstFace hx) (by omega) (by omega) (by omega))
  exact e.toEquiv.subsingleton

end StatementNotions
