import Canon.Lemmas.QuantumAffine.SingularVector
import Canon.Lemmas.QuantumAffine.Subquotient

/-!
# Simple modules for the currents at one node

A simple module for the currents at node `i` and all Cartan modes stays simple for the rank-one
action at `i`, and its eigenspaces are the eigenspaces of that action: those of the highest
monomial times inverse root monomials at `i`, which restriction to the node tells apart.
-/

open Module

namespace QuantumAffine

variable {K I V : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype I] [DecidableEq I]

namespace LoopAction

variable {C : I → I → ℤ} {d : I → ℕ} {q : Kˣ} (A : LoopAction C d q V)

/-- With currents at node `i` only, the layers over a highest vector lie in the eigenspaces of
the translate of the root lattice of `i` through the highest monomial. -/
theorem layer_le_nodeCoset [IsAlgClosed K] [FiniteDimensional K V] (hdiag : ∀ i, C i i = 2)
    (hoff : ∀ i j, i ≠ j → C i j ≤ 0) (hd : ∀ i, 0 < d i) (hq : ¬ IsOfFinOrder q) {i : I}
    (hA : A.OnlyNode i) {v : V} {m : I × Kˣ →₀ ℤ}
    (hv : ∀ x, A.cartan x v = monomialEigen d q m x • v) (k : ℕ) :
    A.layer v k ≤ ⨆ r ∈ Set.range (fun n => m + nodeRoots C d q i n),
      A.lSpace (monomialEigen d q r) := by
  induction k with
  | zero =>
    refine le_trans ?_ (le_biSup (fun r => A.lSpace (monomialEigen d q r))
      (⟨0, by simp⟩ : m ∈ Set.range fun n => m + nodeRoots C d q i n))
    rw [layer, Submodule.span_singleton_le_iff_mem]
    exact (Submodule.mem_iInf _).mpr fun x =>
      End.eigenspace_le_maxGenEigenspace (End.mem_eigenspace_iff.mpr (hv x))
  | succ k ih =>
    refine A.lowered_le_iSup_lSpace hdiag hoff hd hq ?_ ih
    rintro _ ⟨n, rfl⟩ j c ⟨l, hl⟩
    obtain rfl : j = i := by_contra fun hj => hl (hA j hj l).2
    exact ⟨n - Finsupp.single c 1, by simp [map_sub, nodeRoots_single, add_sub_assoc]⟩

/-- The rank-one action of a simple module for one node is simple, and its eigenspaces are those
of the module. -/
theorem rankOne_of_simple [IsAlgClosed K] [FiniteDimensional K V] (hdiag : ∀ i, C i i = 2)
    (hoff : ∀ i j, i ≠ j → C i j ≤ 0) (hd : ∀ i, 0 < d i) (hq : ¬ IsOfFinOrder q)
    (hsh : ShortStrings C d) {i : I} (hA : A.OnlyNode i) (hf : A.FullAt i) (hs : A.IsSimple)
    {v : V} {m : I × Kˣ →₀ ℤ} (hv0 : v ≠ 0)
    (hv : ∀ x, A.cartan x v = monomialEigen d q m x • v) (hplus : ∀ j n, A.xPlus j n v = 0) :
    (A.rankOne i (hdiag i) hf).IsSimple ∧
      (∀ r, A.lSpace (monomialEigen d q r) ≠ ⊥ → ∃ n, r = m + nodeRoots C d q i n) ∧
      ∀ n, A.lSpace (monomialEigen d q (m + nodeRoots C d q i n)) =
        (A.rankOne i (hdiag i) hf).lSpace
          (monomialEigen (fun _ => 1) (q ^ d i) (nodeExponent i (m + nodeRoots C d q i n))) := by
  set B := A.rankOne i (hdiag i) hf
  set eig := fun n => monomialEigen d q (m + nodeRoots C d q i n) with heig
  set eig' := fun n => monomialEigen (fun _ : Unit => 1) (q ^ d i)
    (nodeExponent i (m + nodeRoots C d q i n)) with heig'
  have hd' : ∀ j, (q : K) ^ d j - ((q : K) ^ d j)⁻¹ ≠ 0 := fun j => sub_inv_pow_ne_zero hq (hd j)
  have htop := A.iSup_layer_eq_top hd' hv hplus hv0 hs
  have hcover : ⊤ ≤ ⨆ n, A.lSpace (eig n) := htop.symm.le.trans (iSup_le fun k =>
    (A.layer_le_nodeCoset hdiag hoff hd hq hA hv k).trans (iSup₂_le fun r hr => by
      obtain ⟨n, rfl⟩ := hr
      exact le_iSup (fun n => A.lSpace (eig n)) n))
  have hinj' : Function.Injective eig' := fun n n' h => nodeRoots_eq_of_nodeExponent_eq (hd i) hq
    (monomialEigen_injective (fun _ => one_pos) (fun hf' => hq (hf'.of_pow (hd i).ne')) h)
  have hle : ∀ n, A.lSpace (eig n) ≤ B.lSpace (eig' n) := fun n u hu => by
    refine (Submodule.mem_iInf _).mpr fun x => ?_
    show u ∈ (A.cartan (nodeIndex i x)).maxGenEigenspace (eig' n x)
    simp only [heig', monomialEigen_nodeExponent]
    exact (Submodule.mem_iInf _).mp hu (nodeIndex i x)
  refine ⟨fun W hp hm hc => ?_, fun r hr => ?_, fun n => ?_⟩
  · by_cases hW : W = ⊥
    · exact Or.inl hW
    right
    have hWnt : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hW
    have hst : B.IsStable W := ⟨fun u n => hp u n, fun u n => hm u n, fun x => hc x⟩
    obtain ⟨u, p, hu0, hukill, -⟩ := (LoopAction.restrict hst).exists_singular_eigenvector
      (i := ()) rfl one_pos (fun hf' => hq (hf'.of_pow (hd i).ne'))
      (fun j hj => (hj (Subsingleton.elim j ())).elim)
    have hsing : (u : V) ∈ A.singularVectors := by
      rw [A.mem_singularVectors]
      intro j n
      by_cases hj : j = i
      · subst hj
        exact congrArg Subtype.val (hukill () n)
      · rw [(hA j hj n).1, LinearMap.zero_apply]
    have hdec : (u : V) ∈ Submodule.span K {v} ⊔ ⨆ k, A.layer v (k + 1) := by
      refine (iSup_le fun k => ?_ : (⨆ k, A.layer v k) ≤ _) (htop.symm ▸ Submodule.mem_top)
      rcases k with - | k
      · exact le_sup_left
      · exact (le_iSup (fun k => A.layer v (k + 1)) k).trans le_sup_right
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hdec
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp ha
    have hb0 : b = 0 := (Submodule.mem_bot K).mp
      (A.iSup_layer_succ_inf_singularVectors hdiag hoff hd hq hsh hv hv0 hs ▸ ⟨hb, by
        rw [show b = (u : V) - c • v from eq_sub_of_add_eq' hab]
        exact A.singularVectors.sub_mem hsing
          (A.singularVectors.smul_mem c (A.mem_singularVectors.mpr hplus))⟩)
    rw [hb0, add_zero] at hab
    have hc0 : c ≠ 0 := fun h0 => hu0 (Subtype.ext (by simp [← hab, h0]))
    have hvW : v ∈ W := (W.smul_mem_iff hc0).mp (hab ▸ u.2)
    refine eq_top_iff.mpr (htop.symm.le.trans (iSup_le fun k => ?_))
    induction k with
    | zero => exact (Submodule.span_singleton_le_iff_mem _ _).mpr hvW
    | succ k ih =>
      refine A.lowered_le fun j n w hw => ?_
      by_cases hj : j = i
      · subst hj
        exact hm () n (ih hw)
      · rw [(hA j hj n).2, LinearMap.zero_apply]
        exact W.zero_mem
  · by_contra hne
    push Not at hne
    refine hr (eq_bot_iff.mpr fun u hu => ?_)
    refine Submodule.disjoint_def.mp (A.iSupIndep_lSpace (monomialEigen d q r)) u hu ?_
    refine (hcover.trans (iSup_le fun n => le_biSup A.lSpace ?_) :
      (⊤ : Submodule K V) ≤ A.otherSpaces (monomialEigen d q r)) Submodule.mem_top
    exact fun he => hne n (monomialEigen_injective hd hq he).symm
  · refine le_antisymm (hle n) fun u hu => ?_
    have hsplit : ⊤ ≤ A.lSpace (eig n) ⊔ B.otherSpaces (eig' n) :=
      hcover.trans (iSup_le fun n' => by
        rcases eq_or_ne n' n with rfl | hn
        · exact le_sup_left
        · exact ((hle n').trans (le_biSup B.lSpace
            (show eig' n' ∈ {r | r ≠ eig' n} from fun he => hn (hinj' he)))).trans le_sup_right)
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp (hsplit (Submodule.mem_top (x := u)))
    rw [Submodule.disjoint_def.mp (B.iSupIndep_lSpace (eig' n)) b
      ((Submodule.add_mem_iff_right _ (hle n ha)).mp hu) hb, add_zero]
    exact ha

end LoopAction

end QuantumAffine
