/-
General curves are not fixed by a relabelling.
-/
import Canon.Lemmas.StableMappingClass.Recon.Comparison.ExtraMarkContinuity
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.Multiplicity.ForgetTransfer
import Canon.Lemmas.StableMappingClass.Recon.Framed.VectorRigidity
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.Compact
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.PointIntegral
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Model.Separate

/-!
# Relabellings move general curves

A relabelling fixes no open set of classes once only finitely many points of a curve can carry
the last label in a class it fixes: a last mark could otherwise be moved along the curve.  This
holds when it is not the identity and the curve stays stable without two marks, and when it
exchanges two of the marks of a four-pointed sphere.

## Main results

* `StableMappingClass.Recon.dense_relabelMap_ne`: the classes moved are dense.
* `StableMappingClass.Recon.dense_relabelMap_swap`: so are those moved by exchanging two marks.
-/

open Function Set Topology StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

variable {g m : ℕ}

/-- Where only finitely many points can carry the last label, general curves are moved. -/
private theorem dense_relabelMap_ne_of_finite (h₁ : 2 < 2 * g + (m + 1))
    {σ : Equiv.Perm (Fin (m + 2))} (hfin : ∀ C : StableNodalCurve g (m + 1), C.nodes = 0 →
      {x | x ∉ range C.mark ∧ ∃ φ : RiemannSurface.Biholomorph C.carrier C.carrier,
        ∀ j, φ.toEquiv (Fin.snoc (α := fun _ => C.carrier) C.mark x j) =
          Fin.snoc (α := fun _ => C.carrier) C.mark x (σ j)}.Finite) :
    Dense {z : StableNodalCurve.Moduli g (m + 2) | relabelMap g σ z ≠ z} := by
  refine dense_iff_inter_open.2 fun U hU hne => ?_
  by_contra hfix
  rw [not_nonempty_iff_eq_empty, eq_empty_iff_forall_notMem] at hfix
  obtain ⟨z, hzU, hz⟩ := (dense_smooth exists_modelFamily).inter_open_nonempty U hU hne
  obtain ⟨C', hC', rfl⟩ := hz
  obtain ⟨C, hC, x₀, hx₀, f, hf⟩ := exists_isNodalIso_extraMark h₁ hC'
  -- the points near `x₀`
  let V : Set C.carrier := extraMarkClass C ⁻¹' U \ range C.mark
  have hV : IsOpen V :=
    (hU.preimage (continuous_extraMarkClass hC h₁)).sdiff (finite_range C.mark).isClosed
  have hx₀V : x₀ ∈ V := ⟨by
    rw [mem_preimage, extraMarkClass_eq_mk_extraMark hC hx₀, ← mk_eq_mk_iff.2 ⟨f, hf⟩]
    exact hzU, hx₀⟩
  refine infinite_of_isOpen_mem hV hx₀V ((hfin C hC).subset fun x hx => ?_)
  obtain ⟨hxU, hxm⟩ := hx
  rw [mem_preimage, extraMarkClass_eq_mk_extraMark hC hxm] at hxU
  obtain ⟨D, hD, hP⟩ := exists_presented_relabelMap (isPresented_self (extraMark C hC x hxm)) σ
  obtain ⟨φ, -, hφ⟩ := hP.of_mk_eq (hD.symm.trans (not_not.1 fun he => hfix _ ⟨hxU, he⟩))
  refine ⟨hxm, φ, fun j => ?_⟩
  have := (hφ (σ j)).symm
  dsimp only at this
  rwa [σ.symm_apply_apply] at this

/-- A relabelling moving the last label moves general curves. -/
private theorem dense_relabelMap_ne_of_last (h : 2 < 2 * g + m) {σ : Equiv.Perm (Fin (m + 2))}
    (hσ : σ (Fin.last (m + 1)) ≠ Fin.last (m + 1)) :
    Dense {z : StableNodalCurve.Moduli g (m + 2) | relabelMap g σ z ≠ z} := by
  refine dense_relabelMap_ne_of_finite (by omega) fun C hC => ?_
  obtain ⟨k, hk⟩ : ∃ k : Fin (m + 1), σ.symm (Fin.last (m + 1)) = k.castSucc :=
    ⟨(σ.symm (Fin.last (m + 1))).castPred fun he => hσ (σ.eq_symm_apply.1 he.symm),
      (Fin.castSucc_castPred _ _).symm⟩
  have hlast : ∀ i : Fin m, σ (k.succAbove i).castSucc ≠ Fin.last (m + 1) := fun i he =>
    k.succAbove_ne i (Fin.castSucc_injective _ ((σ.eq_symm_apply.2 he).trans hk))
  obtain ⟨D, d, hD, hDm⟩ := exists_smooth_curve C hC (C.mark ∘ k.succAbove)
    (C.injective_mark.comp Fin.succAbove_right_injective) h
  have hmove : ∀ (x : C.carrier) (φ : RiemannSurface.Biholomorph C.carrier C.carrier),
      (∀ j, φ.toEquiv (Fin.snoc (α := fun _ => C.carrier) C.mark x j) =
        Fin.snoc (α := fun _ => C.carrier) C.mark x (σ j)) →
      φ.toEquiv (C.mark k) = x ∧ ∀ i : Fin m, φ.toEquiv (C.mark (k.succAbove i)) =
        C.mark ((σ (k.succAbove i).castSucc).castPred (hlast i)) := fun x φ hφ => by
    refine ⟨?_, fun i => ?_⟩
    · have := hφ k.castSucc
      rwa [Fin.snoc_castSucc, ← hk, σ.apply_symm_apply, Fin.snoc_last] at this
    · have := hφ (k.succAbove i).castSucc
      rw [← Fin.snoc_castSucc (α := fun _ => C.carrier) x C.mark
        ((σ (k.succAbove i).castSucc).castPred (hlast i)), Fin.castSucc_castPred]
      simpa using this
  rcases eq_empty_or_nonempty {x | x ∉ range C.mark ∧ ∃ φ : RiemannSurface.Biholomorph C.carrier
      C.carrier, ∀ j, φ.toEquiv (Fin.snoc (α := fun _ => C.carrier) C.mark x j) =
        Fin.snoc (α := fun _ => C.carrier) C.mark x (σ j)} with h0 | ⟨x₀, -, φ₀, hφ₀'⟩
  · exact h0 ▸ finite_empty
  -- the biholomorphisms differ by automorphisms of the curve without the two marks
  obtain ⟨-, hφ₀⟩ := hmove x₀ φ₀ hφ₀'
  have := finite_automorphisms h D
  refine (finite_range fun ψ : automorphisms D =>
    φ₀.toEquiv (d.toEquiv.symm (ψ.1 (d.toEquiv (C.mark k))))).subset ?_
  rintro x ⟨-, φ, hφ'⟩
  obtain ⟨hφk, hφ⟩ := hmove x φ hφ'
  let ψ := biholTrans (biholTrans (biholSymm d) (biholTrans φ (biholSymm φ₀))) d
  have hψ : IsNodalIso D D ψ := ⟨by rw [nodePairs_eq_empty hD, image_empty], fun i => by
    simp [ψ, biholTrans, biholSymm, hDm, hφ, ← hφ₀]⟩
  exact ⟨⟨ψ.toEquiv, mem_automorphisms.2 ⟨ψ, hψ, rfl⟩⟩, by
    simp [ψ, biholTrans, biholSymm, hφk]⟩

/-- **A relabelling other than the identity moves general curves.** -/
theorem dense_relabelMap_ne (h : 2 < 2 * g + m) {σ : Equiv.Perm (Fin (m + 2))} (hσ : σ ≠ 1) :
    Dense {z : StableNodalCurve.Moduli g (m + 2) | relabelMap g σ z ≠ z} := by
  obtain ⟨k, hk⟩ : ∃ k, σ k ≠ k := not_forall.1 fun hk => hσ (Equiv.ext hk)
  set τ : Equiv.Perm (Fin (m + 2)) := Equiv.swap k (Fin.last (m + 1))
  have hτ : ∀ z : StableNodalCurve.Moduli g (m + 2), relabelMap g τ (relabelMap g τ z) = z :=
    fun z => by rw [← relabelMap_mul, Equiv.swap_mul_self, relabelMap_one]
  let T : StableNodalCurve.Moduli g (m + 2) ≃ₜ StableNodalCurve.Moduli g (m + 2) :=
    ⟨⟨relabelMap g τ, relabelMap g τ, hτ, hτ⟩, (relabelMap g τ).continuous,
      (relabelMap g τ).continuous⟩
  have hlast : (τ * σ * τ) (Fin.last (m + 1)) ≠ Fin.last (m + 1) := fun he =>
    hk <| τ.injective <| by simpa [τ] using he
  refine ((dense_relabelMap_ne_of_last h hlast).preimage T.isOpenMap).mono fun z
    (hz : relabelMap g (τ * σ * τ) (T z) ≠ T z) he => hz ?_
  show relabelMap g (τ * σ * τ) (relabelMap g τ z) = relabelMap g τ z
  rw [relabelMap_mul, relabelMap_mul, hτ, he]

/-- **Exchanging two marks moves general curves**, also those of four-pointed spheres. -/
theorem dense_relabelMap_swap (h : 2 < 2 * g + m ∨ g = 0 ∧ m = 2) :
    Dense {z : StableNodalCurve.Moduli g (m + 2) | relabelMap g
      (Equiv.swap (Fin.last m).castSucc (Fin.last (m + 1))) z ≠ z} := by
  rcases h with h | ⟨rfl, rfl⟩
  · exact dense_relabelMap_ne_of_last h
      (by rw [Equiv.swap_apply_right]; exact Fin.castSucc_ne_last _)
  refine dense_relabelMap_ne_of_finite (by omega) fun C hC => ?_
  have := C.compactSpace
  have := connectedSpace_carrier_of_nodes_eq_zero C hC
  obtain ⟨-, h0⟩ := smooth_of_zero_three C
  obtain ⟨f, hf⟩ := exists_isAffineCoordinate h0 (C.mark 0)
  have hne : ∀ {i j : Fin 3}, i ≠ j → C.mark i ≠ C.mark j := fun hij => C.injective_mark.ne hij
  set b := f (C.mark 1)
  set d := f (C.mark 2) - b
  have hd : d ≠ 0 := sub_ne_zero.2 fun he => hne (show (2 : Fin 3) ≠ 1 by decide)
    ((hf.existsUnique _).unique ⟨hne (by decide), he⟩ ⟨hne (by decide), rfl⟩)
  refine (({b + d, b - d} : Set ℂ).toFinite.image fun c => (hf.existsUnique c).choose).subset ?_
  rintro x ⟨hx, φ, hφ⟩
  have h₀ : φ.toEquiv (C.mark 0) = C.mark 0 := by
    have := hφ (0 : Fin 3).castSucc
    rwa [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide), Fin.snoc_castSucc] at this
  have h₁ : φ.toEquiv (C.mark 1) = C.mark 1 := by
    have := hφ (1 : Fin 3).castSucc
    rwa [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide), Fin.snoc_castSucc] at this
  have h₂ : φ.toEquiv (C.mark 2) = x := by
    have := hφ (Fin.last 2).castSucc
    rwa [Equiv.swap_apply_left, Fin.snoc_castSucc, Fin.snoc_last] at this
  have h₃ : φ.toEquiv x = C.mark 2 := by
    have := hφ (Fin.last 3)
    rwa [Equiv.swap_apply_right, Fin.snoc_castSucc, Fin.snoc_last] at this
  have hxj : ∀ j, x ≠ C.mark j := fun j hj => hx ⟨j, hj.symm⟩
  have hb : f x - b ≠ 0 := sub_ne_zero.2 fun he =>
    hxj 1 ((hf.existsUnique _).unique ⟨hxj 0, he⟩ ⟨hne (by decide), rfl⟩)
  -- the biholomorphism is an affine map in the coordinate
  obtain ⟨E, hE₀, hE⟩ := exists_biholomorph_of_isAffineCoordinate hf hf (div_ne_zero hb hd)
    (b - (f x - b) / d * b)
  have hfix : ∀ y, E.toEquiv y = φ.toEquiv y := fun y => by
    have := apply_eq_self_of_fixed_points h0 (biholTrans E (biholSymm φ)) (hne (i := 0) (j := 1)
      (by decide)) (hne (i := 0) (j := 2) (by decide)) (hne (i := 1) (j := 2) (by decide))
      ?_ ?_ ?_ y
    · exact φ.toEquiv.symm_apply_eq.1 this
    all_goals refine φ.toEquiv.symm_apply_eq.2 ?_
    · rw [h₀, hE₀]
    · refine h₁.symm ▸ (hf.existsUnique b).unique ⟨(hE _ (hne (by decide))).1, ?_⟩
        ⟨hne (by decide), rfl⟩
      rw [(hE _ (hne (by decide))).2]
      ring
    · refine h₂.symm ▸ (hf.existsUnique (f x)).unique ⟨(hE _ (hne (by decide))).1, ?_⟩
        ⟨hxj 0, rfl⟩
      rw [(hE _ (hne (by decide))).2, div_mul_eq_mul_div, div_mul_eq_mul_div]
      field_simp
      ring
  have hsq : (f x - b) ^ 2 = d ^ 2 := by
    have hval := (hE x (hxj 0)).2
    rw [hfix, h₃] at hval
    have hval' : f (C.mark 2) = (f x - b) / d * f x + (b - (f x - b) / d * b) := hval
    field_simp at hval'
    linear_combination -hval'
  refine ⟨f x, ?_, ((hf.existsUnique (f x)).choose_spec.2 x ⟨hxj 0, rfl⟩).symm⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with he | he
  · exact Or.inl (by linear_combination he)
  · exact Or.inr (by simp only [mem_singleton_iff]; linear_combination he)

end StableMappingClass.Recon
