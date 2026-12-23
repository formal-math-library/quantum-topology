/-
The values of trihedral and tetrahedral networks of modules of quantum `sl₂`.
-/
import Canon.Lemmas.Links2.Proofs.QuantumGroup.SixJ
import Canon.Lemmas.Links2.Proofs.StrandShift.Tetrahedron
import Canon.Lemmas.Links3.Proofs.TemperleyLieb.StrandVertex
import Canon.Lemmas.SixJ.VertexNetwork

/-!
# The values of trihedral and tetrahedral networks

A network of trivalent vertices between modules of quantum `sl₂` that is cut open at one edge is a
multiple of the identity of the module on this edge.  The factors are the trihedral and the
tetrahedral coefficients divided by the quantum dimension.
-/

noncomputable section

universe u

namespace Published3.Links.FreeStrands

open CategoryTheory Canon Canon.TL

section Unit

variable {k : Type*} [CommRing k] {δ : k}

/-- The sum of the coefficients of the diagrams in a morphism of the Temperley–Lieb category. -/
def total (n m : ℕ) : (TLCat.of δ n ⟶ TLCat.of δ m) →ₗ[k] k :=
  (TL.basis δ n m).constr k fun _ => (1 : k)

theorem total_diagram {n m : ℕ} (D : PlanarMatching n m) : total n m (diagram δ D) = 1 := by
  rw [total, ← TL.basis_apply, Module.Basis.constr_basis]

/-- Different multiples of the unit are different stable tangles. -/
theorem smul_one_injective : Function.Injective fun r : k => r • (1 : StableTangle δ) := by
  have h : ∀ n m (f : TLCat.of δ n ⟶ TLCat.of δ m),
      total (n + 1) (m + 1) (tensorHom δ f (𝟙 (TLCat.of δ 1))) = total n m f := fun n m f => by
    induction f using hom_induction with
    | h0 => simp [zero_tensorHom]
    | hadd f g hf hg => simp [add_tensorHom, hf, hg]
    | hsingle D r =>
      rw [smul_tensorHom, map_smul, map_smul, tensorHom_diagram_id, total_diagram, total_diagram]
  refine Function.LeftInverse.injective (g := stableLift total h) fun r => ?_
  rw [map_smul, stableTangle_one_def, stableLift_stableOf, ← diagram_id, total_diagram, smul_eq_mul,
    mul_one]

end Unit

variable {K : Type*} [Field K] {q : Kˣ} {δ : K} {A : Type*} [Ring A] [Algebra K A]
  (S : StrandShift δ A) (hδ : δ = -Canon.qInt q 2)

/-- The value of an identity is one. -/
theorem value_id (n : ℕ) : value S n n (𝟙 (TemperleyLiebB.TLCat.obj K δ n)) = 1 :=
  (congrArg (fun h => eval S (stableOf h)) (TemperleyLieb.homEquiv_id δ n)).trans
    ((congrArg (eval S) (stableOf_id n)).trans (map_one _))

/-- Numbers of points may be written in different ways. -/
theorem value_eqToHom {n m : ℕ} (h : n = m) :
    value S n m (eqToHom (congrArg (TemperleyLiebB.TLCat.obj K δ) h)) = 1 := by
  subst h
  exact value_id S n

include hδ

/-- The value of the Jones–Wenzl element is the Jones–Wenzl idempotent. -/
theorem value_jonesWenzl (n : ℕ) :
    value S n n (TemperleyLiebB.jonesWenzl K δ n) = S.projection q n := by
  refine (congrArg (fun h => eval S (stableOf h)) (TemperleyLieb.homEquiv_jonesWenzl δ n)).trans ?_
  rw [← projection_stableStrands q hδ, eval_projection]

/-- **Merges are trivalent vertices upside down**, in terms of their colours. -/
theorem value_covertex_of_isAdmissible {a b c : ℕ}
    (h : GenusTwoDAHA.IsAdmissible ![(a : ℤ), b, c]) :
    value S (a + b) c (Recoupling.covertex K δ a b c) = S.mergeOf q a b c := by
  obtain ⟨h1, h2, h3⟩ := Recoupling.strands_of_isAdmissible h
  exact value_covertex S hδ (by omega) (by omega) (by omega)

end Published3.Links.FreeStrands

namespace Published3.QuantumSl2

open CategoryTheory TemperleyLiebB Recoupling
open CategoryTheory.MonoidalCategory hiding tensorHom tensorHom_comp_tensorHom
open Published3.Links.FreeStrands
open TuraevViro (Admissible)

variable {k : Type u} [Field k] {a b c m n d r : ℕ}

theorem isAdmissible_of_admissible {i j l : ℕ} (h : Admissible r i j l) :
    GenusTwoDAHA.IsAdmissible ![(i : ℤ), j, l] := by
  obtain ⟨-, -, -, h1, h2, h3, ⟨s, hs⟩, -⟩ := h
  refine ⟨fun x => ?_, fun x => ?_, s, ?_⟩
  · fin_cases x <;> simp
  · fin_cases x <;> simp <;> omega
  · simp
    omega

/-- The loop value of the tilting modules of quantum `sl₂` is `-[2]`. -/
theorem loopValue_eq (q : kˣ) : -(q : k) - (q : k)⁻¹ = -Canon.qInt q 2 := by
  have h := TuraevViro.qInt_natCast_eq_other q 2
  rw [Nat.cast_ofNat] at h
  have h2 : Int.sign 2 = 1 := rfl
  rw [← h]
  simp [QuantumGroup.qInt, Finset.sum_range_succ, h2]
  ring

/-- An endomorphism of the object `d` of the Temperley–Lieb category that absorbs the Jones–Wenzl
element acts on `V_d` by the value of its closure divided by the quantum dimension. -/
theorem weylSummand_comp_diagramHom {q : kˣ}
    (hq : ∀ j : ℕ, 0 < j → j < r → QuantumGroup.qInt q (j : ℤ) ≠ 0)
    {hd : ∀ j : ℕ, 1 ≤ j → j ≤ d → QuantumGroup.qInt q (j : ℤ) ≠ 0} {δ : k}
    (hδ : δ = -(q : k) - (q : k)⁻¹) (hdr : d + 1 < r)
    {x : Diagram d d →₀ k} (hx : compose δ (jonesWenzl k δ d) x = x) {s : k}
    (hs : (Canon.TL.stableStrands δ).arcCap d * value (Canon.TL.stableStrands δ) d d x *
      (Canon.TL.stableStrands δ).arcCup d = s • 1) :
    (weylSummand q d hd).i ≫ diagramHom q x ≫ (weylSummand q d hd).r =
      (s / ((-1) ^ d * QuantumGroup.qInt q (d + 1 : ℕ))) • 𝟙 _ := by
  have hδ' : δ = -Canon.qInt q 2 := hδ.trans (loopValue_eq q)
  have hq' : ∀ j : ℕ, 0 < j → j < r → Canon.qInt q (j : ℤ) ≠ 0 := fun j h0 hj => by
    rw [← TuraevViro.qInt_natCast_eq_other]
    exact hq j h0 hj
  have h2 : value (Canon.TL.stableStrands δ) d d x =
      x (Diagram.id d) • (Canon.TL.stableStrands δ).projection q d :=
    (congrArg (value _ d d) (hx.symm.trans (mul_jonesWenzl (hδ ▸ isUnit_eval_S hd) x))).trans
      ((map_smul (value (Canon.TL.stableStrands δ) d d) _ _).trans
        (congrArg _ (value_jonesWenzl _ hδ' d)))
  rw [h2, mul_smul_comm, smul_mul_assoc, Canon.StrandShift.arcCap_mul_projection_mul_arcCup _
    hδ' hq' (Nat.lt_of_succ_lt hdr), smul_smul, ← TuraevViro.qInt_natCast_eq_other] at hs
  have h3 := smul_one_injective hs
  rw [diagramHom_comp_r, Linear.comp_smul, Retract.retract, ← h3, mul_div_cancel_right₀]
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) (hq _ d.succ_pos hdr)

variable {A : kˣ} (hq : ∀ j : ℕ, 0 < j → j < r → QuantumGroup.qInt (A ^ 2) (j : ℤ) ≠ 0)
  {ha : ∀ j : ℕ, 1 ≤ j → j ≤ a → QuantumGroup.qInt (A ^ 2) (j : ℤ) ≠ 0}
  {hb : ∀ j : ℕ, 1 ≤ j → j ≤ b → QuantumGroup.qInt (A ^ 2) (j : ℤ) ≠ 0}
  {hc : ∀ j : ℕ, 1 ≤ j → j ≤ c → QuantumGroup.qInt (A ^ 2) (j : ℤ) ≠ 0}
  {hm : ∀ j : ℕ, 1 ≤ j → j ≤ m → QuantumGroup.qInt (A ^ 2) (j : ℤ) ≠ 0}
  {hn : ∀ j : ℕ, 1 ≤ j → j ≤ n → QuantumGroup.qInt (A ^ 2) (j : ℤ) ≠ 0}
  {hd : ∀ j : ℕ, 1 ≤ j → j ≤ d → QuantumGroup.qInt (A ^ 2) (j : ℤ) ≠ 0}

include hq

/-- **The trihedral coefficient** is the value of the theta graph: a vertex followed by the
reflected vertex is a multiple of the identity of `V_c`, and the factor times the quantum dimension
`(-1) ^ c [c + 1]` of `V_c` is `θ(a, b, c)`. -/
theorem weylVertex_comp_weylCovertex_eq (h : Admissible r a b c) :
    weylVertex (A ^ 2) ha hb hc ≫ weylCovertex (A ^ 2) ha hb hc =
      (TuraevViro.theta A a b c / ((-1) ^ c * QuantumGroup.qInt (A ^ 2) (c + 1 : ℕ))) • 𝟙 _ := by
  have hr : c + 1 < r := h.2.2.1
  have hδ := loopValue_eq (A ^ 2)
  have h1 := jonesWenzl_comp_vertex (a := a) (b := b) (isUnit_eval_S hc)
  generalize hδ' : -((A ^ 2 : kˣ) : k) - ((A ^ 2 : kˣ) : k)⁻¹ = δ at hδ h1
  have key : ∀ {B C : TLCat k δ} {w : B ⟶ B} {u : B ⟶ C} (v : C ⟶ B), w ≫ u = u →
      w ≫ u ≫ v = u ≫ v := fun v h => by rw [← Category.assoc, h]
  have h2 := value_comp (Canon.TL.stableStrands δ) (vertex k δ a b c) (covertex k δ a b c)
  rw [value_vertex_of_isAdmissible _ hδ (isAdmissible_of_admissible h),
    value_covertex_of_isAdmissible _ hδ (isAdmissible_of_admissible h)] at h2
  have h3 := Canon.StrandShift.thetaClosure_eq_thetaCoefficient (Canon.TL.stableStrands δ) hδ
    (r := r) (fun j h0 hj => by
      rw [← TuraevViro.qInt_natCast_eq_other]
      exact hq j h0 hj) (by omega) ((TuraevViro.admissible_iff_other (by omega) _ _ _).1 h)
  rw [Published2.Links.QuantumGroup.thetaCoefficient_eq, ← h2] at h3
  have h4 := weylSummand_comp_diagramHom (hd := hc) hq hδ'.symm hr (key _ h1) h3
  subst hδ'
  exact weylVertex_comp_weylCovertex.trans h4

/-- **The tetrahedral coefficient** is the value of the tetrahedral network. -/
theorem weylNetwork_eq_tet (h₁ : Admissible r a b m) (h₂ : Admissible r m c d)
    (h₃ : Admissible r b c n) (h₄ : Admissible r a n d) :
    weylVertex (A ^ 2) ha hn hd ≫ tiltingWeyl (A ^ 2) a ha ◁ weylVertex (A ^ 2) hb hc hn ≫
        (α_ _ _ _).inv ≫ weylCovertex (A ^ 2) ha hb hm ▷ tiltingWeyl (A ^ 2) c hc ≫
          weylCovertex (A ^ 2) hm hc hd =
      (TuraevViro.tet A m c d n a b / ((-1) ^ d * QuantumGroup.qInt (A ^ 2) (d + 1 : ℕ))) •
        𝟙 _ := by
  have hr : d + 1 < r := h₂.2.2.1
  have hδ := loopValue_eq (A ^ 2)
  have h5 := jonesWenzl_comp_vertex (a := a) (b := n) (isUnit_eval_S hd)
  have h6 := weylNetwork_eq (ha := ha) (hb := hb) (hc := hc) (hm := hm) (hn := hn) (hd := hd)
  generalize hδ' : -((A ^ 2 : kˣ) : k) - ((A ^ 2 : kˣ) : k)⁻¹ = δ at hδ h5
  have key : ∀ {B C : TLCat k δ} {w : B ⟶ B} {u : B ⟶ C} (v : C ⟶ B), w ≫ u = u →
      w ≫ u ≫ v = u ≫ v := fun v h => by rw [← Category.assoc, h]
  let S := Canon.TL.stableStrands δ
  let g₁ := vertex k δ a n d
  let g₂ := TemperleyLiebB.tensorHom (𝟙 (TLCat.obj k δ a)) (vertex k δ b c n)
  let g₃ := eqToHom (congrArg (TLCat.obj k δ) (Nat.add_assoc a b c).symm)
  let g₄ := TemperleyLiebB.tensorHom (covertex k δ a b m) (𝟙 (TLCat.obj k δ c))
  let g₅ := covertex k δ m c d
  have v₁ : value S _ _ g₁ = S.forkOf (A ^ 2) a n d :=
    value_vertex_of_isAdmissible S hδ (isAdmissible_of_admissible h₄)
  have v₂ : value S _ _ g₂ = S.sh a (S.forkOf (A ^ 2) b c n) := by
    rw [value_tensorHom, value_id, one_mul,
      value_vertex_of_isAdmissible S hδ (isAdmissible_of_admissible h₃)]
  have v₃ : value S _ _ g₃ = 1 := value_eqToHom S (Nat.add_assoc a b c).symm
  have v₄ : value S _ _ g₄ = S.mergeOf (A ^ 2) a b m := by
    rw [value_tensorHom, value_id, map_one, mul_one,
      value_covertex_of_isAdmissible S hδ (isAdmissible_of_admissible h₁)]
  have v₅ : value S _ _ g₅ = S.mergeOf (A ^ 2) m c d :=
    value_covertex_of_isAdmissible S hδ (isAdmissible_of_admissible h₂)
  have v : value S d d (g₁ ≫ g₂ ≫ g₃ ≫ g₄ ≫ g₅) = S.mergeOf (A ^ 2) m c d *
      (S.mergeOf (A ^ 2) a b m * S.sh a (S.forkOf (A ^ 2) b c n)) * S.forkOf (A ^ 2) a n d := by
    rw [value_comp, value_comp, value_comp, value_comp, v₁, v₂, v₃, v₄, v₅]
    simp only [mul_assoc, one_mul]
  have perm : Admissible r c n b ∧ Admissible r m a b ∧ Admissible r d n a := by
    simp only [Admissible, Nat.even_iff] at h₁ h₃ h₄ ⊢
    omega
  have h7 := Published2.Links.StrandShift.netClosure_eq_tet S (t := A)
    (hδ.trans (congrArg _ (TuraevViro.qInt_natCast_eq_other _ 2).symm)) hq h₂ perm.1 perm.2.1
    perm.2.2
  have h8 := weylSummand_comp_diagramHom (hd := hd) hq hδ'.symm hr (key _ h5)
    ((congrArg (fun z => S.arcCap d * z * S.arcCup d) v).trans h7)
  subst hδ'
  exact h6.trans h8

end Published3.QuantumSl2
