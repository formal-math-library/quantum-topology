/-
The stages of the tower read as protected stabilisers, and the isomorphisms that stability gives.
-/
import Canon.Lemmas.StableMappingClass.Boundaries.Comparison
import Canon.Lemmas.StableMappingClass.Tower.Complex

/-!
# The stages of the tower as stabilisers

An even stage of the tower with `p` protected handles is a protected stabiliser and an odd one is
the subgroup of one fixing the last `a`.  So stability of the towers gives that fixing the last
`a` and adding a handle at the back induce bijections on homology in a range.

## Main results

* `StableMappingClass.Assembly.bijective_lastIncl`: fixing the last `a`.
* `StableMappingClass.Assembly.bijective_stabExt_back`: adding a handle at the back.
-/

namespace StableMappingClass.Assembly

open GroupStability Boundaries Tower Surface Surface.Johnson

noncomputable section

variable {p : ℕ}

/-- A homomorphism which acts as an inclusion of stages induces bijections when that does. -/
theorem bijective_of_stageIncl {a b ga gb : ℕ} (hab : a ≤ b)
    {La : Subgroup (MulAut (FreeGroup (Fin ga ⊕ Fin ga)))}
    {Lb : Subgroup (MulAut (FreeGroup (Fin gb ⊕ Fin gb)))} (hle : ga ≤ gb) (φ : La →* Lb)
    (hφ : ∀ θ : La, (φ θ).1 = Handles.ext (Fin.castLEOrderEmb hle) θ.1)
    (ha : stageGenus p a = ga) (hb : stageGenus p b = gb)
    (hLa : suffixStabilizer ga p (2 * p + a) = La)
    (hLb : suffixStabilizer gb p (2 * p + b) = Lb) {q : ℕ}
    (h : Function.Bijective (trivialMap (stageIncl p hab) q)) :
    Function.Bijective (trivialMap φ q) := by
  subst ha hb hLa hLb
  rwa [show φ = stageIncl p hab from MonoidHom.ext fun θ => Subtype.ext (hφ θ)]

/-- A stage beyond the end of the chain is the protected stabiliser. -/
theorem suffixStabilizer_of_le {g m : ℕ} (hm : 2 * g ≤ m) :
    suffixStabilizer g p m = protectedStabilizer g p := by
  ext θ
  rw [mem_suffixStabilizer]
  exact ⟨And.left, fun h => ⟨h, fun i hi => absurd (i.isLt.trans_le hm) (not_lt.2 hi)⟩⟩

/-- A stage fixing only the end of the chain is the subgroup fixing the last `a`. -/
theorem suffixStabilizer_last (n : ℕ) :
    suffixStabilizer (n + 1) p (2 * n + 1) = lastStabilizer n p := by
  ext θ
  rw [mem_suffixStabilizer, mem_lastStabilizer]
  have e : chainLoop (n + 1) ⟨2 * n + 1, by omega⟩ = genA (Fin.last n) := by
    refine (chainLoop_two_mul_add_one (Fin.last n)).trans ?_
    rw [chainTail_of_le (by simp), mul_one]
  refine and_congr_right fun _ => ⟨fun h => e ▸ h _ le_rfl, fun h i hi => ?_⟩
  rw [show i = ⟨2 * n + 1, by omega⟩ from Fin.ext (by have := i.isLt; simp only; omega)]
  rwa [e]

variable (f : ℕ → ℕ)

/-- **Fixing the last `a`** is an isomorphism in the range, given stability of the towers. -/
theorem bijective_lastIncl
    (hstab : ∀ p q n, f q ≤ n → Function.Bijective (trivialMap (stageIncl p n.le_succ) q))
    (q k n : ℕ) (hk : k ≤ n) (hf : f q + 2 * k ≤ 2 * n + 1) :
    Function.Bijective (trivialMap (lastIncl n k) q) := by
  have h := hstab k q (2 * n + 1 - 2 * k) (by omega)
  refine bijective_of_stageIncl (p := k) (a := 2 * n + 1 - 2 * k)
    (b := (2 * n + 1 - 2 * k).succ) (Nat.le_succ _) le_rfl (lastIncl n k)
    (fun θ => (ext_castLE_refl θ.1).symm) (by simp only [stageGenus]; omega)
    (by simp only [stageGenus]; omega) ?_ (suffixStabilizer_of_le (by omega)) h
  rw [show 2 * k + (2 * n + 1 - 2 * k) = 2 * n + 1 by omega, suffixStabilizer_last]

/-- **A handle at the back** is an isomorphism in the range, given stability of the towers. -/
theorem bijective_stabExt_back
    (hstab : ∀ p q n, f q ≤ n → Function.Bijective (trivialMap (stageIncl p n.le_succ) q))
    (q g : ℕ) (hf : f q ≤ 2 * g) :
    Function.Bijective (trivialMap (Handles.stabExt (backEmb g)) q) := by
  have h2 : Function.Bijective (trivialMap (stageIncl 0 (show 2 * g ≤ 2 * g + 2 by omega)) q) := by
    have e := stageIncl_trans (p := 0) (Nat.le_succ (2 * g)) (Nat.le_succ (2 * g + 1))
    have h₁ := hstab 0 q (2 * g) hf
    have h₂ := hstab 0 q (2 * g + 1) (by omega)
    rw [← e, trivialMap_comp]
    simp only [CategoryTheory.hom_comp, Function.comp_def] at h₁ h₂ ⊢
    exact h₂.comp h₁
  refine bijective_of_stageIncl _ g.le_succ (Handles.stabExt (backEmb g)) (fun θ => ?_)
    (by simp only [stageGenus]; omega) (by simp only [stageGenus]; omega)
    ((suffixStabilizer_of_le (by omega)).trans protectedStabilizer_zero)
    ((suffixStabilizer_of_le (by omega)).trans protectedStabilizer_zero) h2
  exact congrArg (fun T => Handles.ext T θ.1) (RelEmbedding.ext fun _ => rfl)

end

end StableMappingClass.Assembly
