/-
The homotopy groups of the simplicial set of 2-cocycles.
-/
import Canon.Lemmas.AlgebraicTopology.KanRealization.HomotopyGroups
import Canon.Lemmas.HomotopyGroup.BasepointChange
import Canon.Lemmas.SSet.CocycleLoop

/-!
# The simplicial set of 2-cocycles is an Eilenberg–MacLane space

The realisation of `cocycleSpace A 2` is path connected, has the second homotopy group `A` and no
other non-trivial homotopy group, at every point.

* `SSet.cocycleSpace.pathConnectedSpace_two`
* `SSet.cocycleSpace.nonempty_pi_two_mulEquiv`
* `SSet.cocycleSpace.subsingleton_pi_of_ne_two`
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite
open scoped Topology

namespace SSet.cocycleSpace

variable {A : Type u} [AddCommGroup A]

/-- The value of a 2-cocycle of `Δ[m]` on the triangle `φ`. -/
private def val {m : ℕ} (c : (cocycleSpace A 2) _⦋m⦌) (φ : ⦋2⦌ ⟶ ⦋m⦌) : A :=
  c.1 (stdSimplex.objEquiv.symm φ)

private theorem val_map {m p : ℕ} (c : (cocycleSpace A 2) _⦋m⦌) (θ : ⦋p⦌ ⟶ ⦋m⦌)
    (φ : ⦋2⦌ ⟶ ⦋p⦌) : val ((cocycleSpace A 2).map θ.op c) φ = val c (φ ≫ θ) := by
  rw [val, val, ← gen_map, ← gen_map, op_comp, Functor.map_comp_apply]

private theorem val_δ {m : ℕ} (c : (cocycleSpace A 2) _⦋m + 1⦌) (i : Fin (m + 2))
    (φ : ⦋2⦌ ⟶ ⦋m⦌) : val ((cocycleSpace A 2).δ i c) φ = val c (φ ≫ SimplexCategory.δ i) :=
  val_map c _ φ

private theorem ext_val {m : ℕ} {c d : (cocycleSpace A 2) _⦋m⦌}
    (h : ∀ φ, val c φ = val d φ) : c = d :=
  Subtype.ext (funext fun σ => by
    obtain ⟨φ, rfl⟩ := stdSimplex.objEquiv.symm.surjective σ
    exact h φ)

private theorem sum_val {m : ℕ} (c : (cocycleSpace A 2) _⦋m⦌) (ψ : ⦋3⦌ ⟶ ⦋m⦌) :
    ∑ j : Fin 4, (-1 : ℤ) ^ (j : ℕ) • val c (SimplexCategory.δ j ≫ ψ) = 0 := by
  have h := c.2
  rw [AddMonoidHom.mem_ker, coboundaryHom_apply] at h
  have h' := congrFun h (stdSimplex.objEquiv.symm ψ)
  rw [Pi.zero_apply] at h'
  rw [← h']
  exact Finset.sum_congr rfl fun j _ => rfl

private theorem val_rel {m : ℕ} (c : (cocycleSpace A 2) _⦋m⦌) (ψ : ⦋3⦌ ⟶ ⦋m⦌) :
    val c (SimplexCategory.δ 0 ≫ ψ) - val c (SimplexCategory.δ 1 ≫ ψ) +
      val c (SimplexCategory.δ 2 ≫ ψ) - val c (SimplexCategory.δ 3 ≫ ψ) = 0 := by
  have h := sum_val c ψ
  simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two,
    show ((3 : Fin 4) : ℕ) = 3 from rfl] at h
  norm_num at h
  simpa [sub_eq_add_neg] using h

private def mk {m : ℕ} (f : (⦋2⦌ ⟶ ⦋m⦌) → A)
    (h : ∀ ψ : ⦋3⦌ ⟶ ⦋m⦌,
      f (SimplexCategory.δ 0 ≫ ψ) - f (SimplexCategory.δ 1 ≫ ψ) +
        f (SimplexCategory.δ 2 ≫ ψ) - f (SimplexCategory.δ 3 ≫ ψ) = 0) :
    (cocycleSpace A 2) _⦋m⦌ :=
  ⟨fun σ => f (stdSimplex.objEquiv σ), by
    rw [AddMonoidHom.mem_ker, coboundaryHom_apply]
    funext σ
    obtain ⟨ψ, rfl⟩ := stdSimplex.objEquiv.symm.surjective σ
    change ∑ j : Fin 4, (-1 : ℤ) ^ (j : ℕ) • f (SimplexCategory.δ j ≫ ψ) = 0
    simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two,
      show ((3 : Fin 4) : ℕ) = 3 from rfl]
    norm_num
    simpa [sub_eq_add_neg] using h ψ⟩

private theorem val_mk {m : ℕ} (f : (⦋2⦌ ⟶ ⦋m⦌) → A) (h) (φ : ⦋2⦌ ⟶ ⦋m⦌) :
    val (mk f h) φ = f φ := by
  simp [val, mk]

variable (A) in
/-- The vertex of the zero cocycle. -/
private def origin : (cocycleSpace A 2) _⦋0⦌ := mk (fun _ => 0) fun _ => by simp

private theorem val_const {m : ℕ} (φ : ⦋2⦌ ⟶ ⦋m⦌) :
    val (constSimplex (origin A) m) φ = 0 := by
  rw [constSimplex, val_map]
  exact val_mk _ _ _

/-- A sphere vanishes on every triangle in a face. -/
private theorem val_sphere {n : ℕ} {s : (cocycleSpace A 2) _⦋n + 1⦌}
    (hs : IsSphere (origin A) s) (φ : ⦋2⦌ ⟶ ⦋n + 1⦌) (hφ : ¬ Function.Surjective φ) :
    val s φ = 0 := by
  have h : val ((cocycleSpace A 2).map φ.op s) (𝟙 _) = 0 := by
    rw [hs.map_eq φ hφ]
    exact val_const _
  rwa [val_map, Category.id_comp] at h

/-- The coboundary of a function on edges. -/
private def coboundaryOfEdges {m : ℕ} (B : (⦋1⦌ ⟶ ⦋m⦌) → A) :
    (cocycleSpace A 2) _⦋m⦌ :=
  mk (fun φ => B (SimplexCategory.δ 0 ≫ φ) - B (SimplexCategory.δ 1 ≫ φ) +
      B (SimplexCategory.δ 2 ≫ φ)) fun ψ => by
    have e : ∀ {i j : Fin 3} (_ : i ≤ j),
        SimplexCategory.δ i ≫ SimplexCategory.δ j.succ ≫ ψ =
          SimplexCategory.δ j ≫ SimplexCategory.δ i.castSucc ≫ ψ := fun {i j} h => by
      rw [← Category.assoc, SimplexCategory.δ_comp_δ h, Category.assoc]
    have h00 := e (le_refl (0 : Fin 3))
    have h01 := e (show (0 : Fin 3) ≤ 1 by decide)
    have h02 := e (show (0 : Fin 3) ≤ 2 by decide)
    have h11 := e (le_refl (1 : Fin 3))
    have h12 := e (show (1 : Fin 3) ≤ 2 by decide)
    have h22 := e (le_refl (2 : Fin 3))
    simp only [show (0 : Fin 3).succ = 1 from rfl, show (1 : Fin 3).succ = 2 from rfl,
      show (2 : Fin 3).succ = 3 from rfl, show (0 : Fin 3).castSucc = 0 from rfl,
      show (1 : Fin 3).castSucc = 1 from rfl, show (2 : Fin 3).castSucc = 2 from rfl]
      at h00 h01 h02 h11 h12 h22
    rw [h00, h01, h02, h11, h12, h22]
    abel

private theorem val_coboundaryOfEdges {m : ℕ} (B : (⦋1⦌ ⟶ ⦋m⦌) → A) (φ : ⦋2⦌ ⟶ ⦋m⦌) :
    val (coboundaryOfEdges B) φ =
      B (SimplexCategory.δ 0 ≫ φ) - B (SimplexCategory.δ 1 ≫ φ) +
        B (SimplexCategory.δ 2 ≫ φ) :=
  val_mk _ _ _

/-- The vertices are joined to the zero cocycle by an edge, so the realisation is path
connected. -/
theorem pathConnectedSpace_two : PathConnectedSpace (SSet.toTop.obj (cocycleSpace A 2)) := by
  refine pathConnectedSpace_toTop (v := origin A) fun w => ?_
  set a := val w (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0)
  refine ⟨coboundaryOfEdges (m := 1) fun σ => if σ 0 = 1 ∧ σ 1 = 1 then a else 0,
    ext_val fun φ => ?_, ext_val fun φ => ?_⟩ <;>
  · obtain rfl : φ = SimplexCategory.const ⦋2⦌ ⦋0⦌ 0 := Subsingleton.elim _ _
    rw [val_δ, val_coboundaryOfEdges]
    simp [origin, val_mk, a, SimplexCategory.δ, Fin.succAbove,
      show ∀ (m : ℕ) (i : Fin (m + 1)) (k : Fin 3), SimplexCategory.const ⦋2⦌ ⦋m⦌ i k = i from
        fun _ _ _ => rfl]

/-- Every sphere of dimension one bounds. -/
private theorem exists_face_eq {s : (cocycleSpace A 2) _⦋1⦌}
    (hs : IsSphere (origin A) s) : ∃ y : (cocycleSpace A 2) _⦋2⦌,
      (cocycleSpace A 2).δ (Fin.last 2) y = s ∧
        ∀ i, i ≠ Fin.last 2 → (cocycleSpace A 2).δ i y = constSimplex (origin A) 1 := by
  let cone : (⦋1⦌ ⟶ ⦋1⦌) → (⦋2⦌ ⟶ ⦋1⦌) := fun σ =>
    SimplexCategory.Hom.mk ⟨![0, σ 0, σ 1], by
      refine Fin.monotone_iff_le_succ.2 fun i => ?_
      fin_cases i
      · exact Fin.zero_le _
      · exact σ.toOrderHom.monotone (Fin.zero_le _)⟩
  let b : (⦋1⦌ ⟶ ⦋1⦌) → A := fun σ => val s (cone σ)
  have hb : ∀ φ : ⦋2⦌ ⟶ ⦋1⦌, val s φ =
      b (SimplexCategory.δ 0 ≫ φ) - b (SimplexCategory.δ 1 ≫ φ) +
        b (SimplexCategory.δ 2 ≫ φ) := by
    intro φ
    let ψ : ⦋3⦌ ⟶ ⦋1⦌ := SimplexCategory.Hom.mk ⟨![0, φ 0, φ 1, φ 2], by
      refine Fin.monotone_iff_le_succ.2 fun i => ?_
      fin_cases i
      · exact Fin.zero_le _
      · exact φ.toOrderHom.monotone (Fin.zero_le _)
      · exact φ.toOrderHom.monotone (by decide)⟩
    have h := val_rel s ψ
    have e0 : SimplexCategory.δ 0 ≫ ψ = φ := by
      ext i; fin_cases i <;> rfl
    have e1 : SimplexCategory.δ 1 ≫ ψ = cone (SimplexCategory.δ 0 ≫ φ) := by
      ext i; fin_cases i <;> rfl
    have e2 : SimplexCategory.δ 2 ≫ ψ = cone (SimplexCategory.δ 1 ≫ φ) := by
      ext i; fin_cases i <;> rfl
    have e3 : SimplexCategory.δ 3 ≫ ψ = cone (SimplexCategory.δ 2 ≫ φ) := by
      ext i; fin_cases i <;> rfl
    rw [e0, e1, e2, e3] at h
    rw [← sub_eq_zero, ← h]
    simp only [b]
    abel
  let p : Fin 3 → Fin 2 := ![0, 1, 1]
  have hp : Monotone p := by decide
  let proj : (⦋1⦌ ⟶ ⦋2⦌) → (⦋1⦌ ⟶ ⦋1⦌) := fun σ =>
    SimplexCategory.Hom.mk ⟨fun i => p (σ i), hp.comp σ.toOrderHom.monotone⟩
  let B : (⦋1⦌ ⟶ ⦋2⦌) → A := fun σ =>
    if σ 1 = 2 then 0 else b (proj σ)
  have hzero : ∀ σ : ⦋1⦌ ⟶ ⦋1⦌, σ 0 = σ 1 → b σ = 0 := by
    intro σ hσ
    have h : ¬ Function.Surjective (SimplexCategory.const ⦋2⦌ ⦋1⦌ (σ 0)) := fun h => by
      obtain ⟨i, hi⟩ := h (σ 0 + 1)
      have : σ 0 = σ 0 + 1 := hi
      revert this
      generalize σ 0 = j
      fin_cases j <;> decide
    have e := hb (SimplexCategory.const ⦋2⦌ ⦋1⦌ (σ 0))
    rw [val_sphere hs _ h] at e
    have es : ∀ j : Fin 3,
        SimplexCategory.δ j ≫ SimplexCategory.const ⦋2⦌ ⦋1⦌ (σ 0) = σ := fun j => by
      ext i
      fin_cases i
      · rfl
      · exact congrArg Fin.val hσ
    simpa [es] using e.symm
  refine ⟨coboundaryOfEdges B, ext_val fun φ => ?_, fun i hi => ext_val fun φ => ?_⟩
  · rw [val_δ, val_coboundaryOfEdges, hb]
    have hB : ∀ σ : ⦋1⦌ ⟶ ⦋1⦌, B (σ ≫ SimplexCategory.δ (Fin.last 2)) = b σ := by
      intro σ
      have h2 : ∀ j : Fin 2, (Fin.last 2).succAbove j ≠ 2 := by decide
      have hc : ∀ j : Fin 2, p ((Fin.last 2).succAbove j) = j := by decide
      show (if (Fin.last 2).succAbove (σ 1) = 2 then 0 else b _) = _
      rw [if_neg (h2 _)]
      congr 1
      ext j
      exact congrArg Fin.val (hc _)
    simp only [← Category.assoc, hB]
  · rw [val_δ, val_coboundaryOfEdges, val_const]
    have hB : ∀ σ : ⦋1⦌ ⟶ ⦋1⦌, B (σ ≫ SimplexCategory.δ i) = 0 := by
      intro σ
      simp only [B]
      split_ifs with h
      · rfl
      · apply hzero
        have h' : ∀ i : Fin 3, i ≠ Fin.last 2 → ∀ x y : Fin 2, x ≤ y → i.succAbove y ≠ 2 →
            p (i.succAbove x) = p (i.succAbove y) := by decide
        exact h' i hi _ _ (σ.toOrderHom.monotone (Fin.zero_le _)) h
    simp [← Category.assoc, hB]

/-- The second homotopy group at the zero cocycle is `A`. -/
private theorem nonempty_pi_two_origin :
    Nonempty (π_ 2 (SSet.toTop.obj (cocycleSpace A 2)) (realizationPoint (origin A)) ≃*
      Multiplicative A) := by
  have := cocycleSpace.kanComplex A 2
  refine nonempty_pi_mulEquiv (n := 1)
    (fun s => Multiplicative.ofAdd (val s.1 (𝟙 _))) (fun a => ?_) ?_ ?_
  · have hz : ∀ f : Fin 4 → Fin 3, Monotone f →
        ((if f ∘ (0 : Fin 4).succAbove = id then 1 else 0 : ℤ) -
          (if f ∘ (1 : Fin 4).succAbove = id then 1 else 0) +
          (if f ∘ (2 : Fin 4).succAbove = id then 1 else 0) -
          (if f ∘ (3 : Fin 4).succAbove = id then 1 else 0)) = 0 := by decide
    let c : (cocycleSpace A 2) _⦋2⦌ :=
      mk (fun φ => (if (φ : Fin 3 → Fin 3) = id then 1 else 0 : ℤ) • a.toAdd) fun ψ => by
        rw [← sub_smul, ← add_smul, ← sub_smul]
        exact (congrArg (fun k : ℤ => k • a.toAdd) (hz ψ ψ.toOrderHom.monotone)).trans
          (zero_smul _ _)
    refine ⟨⟨c, fun i => ext_val fun φ => ?_⟩, ?_⟩
    · rw [val_δ, val_mk, val_const, if_neg, zero_smul]
      intro h
      obtain ⟨j, hj⟩ : ∃ j, (φ ≫ SimplexCategory.δ i) j = i := ⟨i, congrFun h i⟩
      exact Fin.succAbove_ne i _ hj
    · show Multiplicative.ofAdd (val c (𝟙 _)) = a
      rw [val_mk, if_pos (by rfl), one_smul]
      rfl
  · rintro y hy ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ rfl rfl rfl
    have h := val_rel y (𝟙 _)
    simp only [Category.comp_id] at h
    have h0 : val y (SimplexCategory.δ 0) = 0 := by
      have e := congrArg (fun z => val z (𝟙 ⦋2⦌)) (hy 0 (by decide))
      simpa [val_δ, val_const] using e
    rw [← ofAdd_add]
    refine congrArg Multiplicative.ofAdd ?_
    simp only [val_δ, Category.id_comp]
    rw [h0] at h
    have key : ∀ p q r : A, 0 - q + r - p = 0 → p + q = r := fun p q r e => by
      rw [← sub_eq_zero, ← neg_eq_zero, ← e]
      abel
    exact key _ _ _ h
  · intro s h0
    have hs : s.1 = constSimplex (origin A) 2 := ext_val fun φ => by
      rw [val_const]
      by_cases hφ : Function.Surjective φ
      · obtain rfl : φ = 𝟙 _ := by
          have h : ∀ f : Fin 3 → Fin 3, Monotone f → Function.Surjective f → f = id := by decide
          ext i
          exact congrArg Fin.val (congrFun (h φ φ.toOrderHom.monotone hφ) i)
        exact h0
      · exact val_sphere s.2 φ hφ
    exact ⟨constSimplex (origin A) 3, by rw [δ_constSimplex, hs],
      fun i _ => δ_constSimplex _ i⟩

/-- The second homotopy group is `A` at every point. -/
theorem nonempty_pi_two_mulEquiv (x : SSet.toTop.obj (cocycleSpace A 2)) :
    Nonempty (π_ 2 (SSet.toTop.obj (cocycleSpace A 2)) x ≃* Multiplicative A) := by
  have := pathConnectedSpace_two (A := A)
  exact nonempty_pi_two_origin.map fun e =>
    (DeltaGeneratedQuillen.transportMulEquiv
      (PathConnectedSpace.somePath (realizationPoint (origin A)) x) 1).trans e

/-- The groups of positive degree other than two are trivial, at every point. -/
theorem subsingleton_pi_of_ne_two (x : SSet.toTop.obj (cocycleSpace A 2)) (n : ℕ) (hn : n ≠ 1) :
    Subsingleton (π_ (n + 1) (SSet.toTop.obj (cocycleSpace A 2)) x) := by
  have := pathConnectedSpace_two (A := A)
  have := cocycleSpace.kanComplex A 2
  suffices Subsingleton
      (π_ (n + 1) (SSet.toTop.obj (cocycleSpace A 2)) (realizationPoint (origin A))) from
    (DeltaGeneratedQuillen.transportMulEquiv
      (PathConnectedSpace.somePath (realizationPoint (origin A)) x) n).toEquiv.subsingleton
  rcases n with _ | _ | n
  · obtain ⟨e⟩ := nonempty_pi_mulEquiv (v := origin A) (n := 0) (Γ := PUnit.{1})
      (fun _ => 1) (fun _ => ⟨⟨_, isSphere_constSimplex _ 0⟩, rfl⟩)
      (fun _ _ _ _ _ _ _ _ => rfl) fun s _ => exists_face_eq s.2
    exact e.toEquiv.subsingleton
  · exact absurd rfl hn
  · refine subsingleton_pi_of_forall_sphere fun s hs => ext_val fun φ => ?_
    rw [val_const]
    refine val_sphere hs φ fun h => ?_
    have := Fintype.card_le_of_surjective (φ : Fin 3 → Fin (n + 2 + 1 + 1)) h
    simp at this
    omega

end SSet.cocycleSpace

end
