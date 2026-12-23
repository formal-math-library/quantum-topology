/-
Charts of a gluing map at a curve with one or two nodes to spare.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Maps.Gluing
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.ProductAtlas

/-!
# One side of a transversal point

Let the pieces of a curve glued along `joins` have charts into which a chart of the curve maps
holomorphically, the curve at a point of the chart keeping the joined nodes being glued from the
curves at the image.  In the chart of a space of pieces this map lies over the gluing map, and if
one join and one node are all the nodes of the curve, then the form of that node in the chart of
its piece vanishes where both do and its derivative restricts to the form of the node.

## Main results

* `StableMappingClass.Recon.apply_eq_of_gluingLift`: the map lies over the gluing map.
* `StableMappingClass.Recon.exists_form_of_gluingLift`: the form of the other node.
-/

open Set Filter Topology Function
open StableMappingClass.Moduli

universe u

noncomputable section

namespace StableMappingClass.Recon

variable {g n d e : ℕ} {ι : Type} {gs ns d' : ι → ℕ}
  {joins : Set (Sym2 (Σ v, Fin (ns v)))} {leg : Fin n → Σ v, Fin (ns v)}

/-- **The map into the pieces lies over the gluing map.** -/
theorem apply_eq_of_gluingLift {N : ℕ} {X Y : Type u} [TopologicalSpace X]
    {c : OrbifoldChart d (StableNodalCurve.Moduli g n)} {ℓ : Fin N → (Fin d → ℂ) →L[ℂ] ℂ}
    {c' : ∀ v, OrbifoldChart (d' v) (StableNodalCurve.Moduli (gs v) (ns v))} {kept : Set (Fin N)}
    {W : Set (Fin d → ℂ)} {ψ : (Fin d → ℂ) → ∀ v, Fin (d' v) → ℂ}
    (hψW : ∀ x ∈ W, ∀ v, ψ x v ∈ (c' v).source)
    (hlift : ∀ x ∈ W, (∀ k, k ∉ kept → ℓ k x = 0) →
      ∃ (C' : StableNodalCurve g n) (Cs' : ∀ v, StableNodalCurve (gs v) (ns v)),
        StableNodalCurve.Moduli.mk C' = c.toFun x ∧
        (∀ v, StableNodalCurve.Moduli.mk (Cs' v) = (c' v).toFun (ψ x v)) ∧
        C'.IsGluing Cs' joins leg)
    {cX : OrbifoldChart e X} {lX : (∀ v, Fin (d' v) → ℂ) → Fin e → ℂ}
    {mX : (∀ v, StableNodalCurve.Moduli (gs v) (ns v)) → X}
    (hcX : ∀ w, (∀ v, w v ∈ (c' v).source) →
      cX.toFun (lX w) = mX fun v => (c' v).toFun (w v))
    {f : X → Y} {eY : StableNodalCurve.Moduli g n → Y}
    (hf : ∀ (C' : StableNodalCurve g n) (Cs' : ∀ v, StableNodalCurve (gs v) (ns v)),
      C'.IsGluing Cs' joins leg →
        f (mX fun v => StableNodalCurve.Moduli.mk (Cs' v)) = eY (StableNodalCurve.Moduli.mk C'))
    {x : Fin d → ℂ} (hx : x ∈ W) (hzero : ∀ k, k ∉ kept → ℓ k x = 0) :
    f (cX.toFun (lX (ψ x))) = eY (c.toFun x) := by
  obtain ⟨C', Cs', hC', hCs', hglue⟩ := hlift x hx hzero
  rw [hcX _ (hψW x hx), ← hC', ← funext hCs']
  exact hf C' Cs' hglue

/-- A gluing of curves without nodes has no more nodes than there are joins. -/
private theorem nodes_le_of_isGluing [Finite ι] {C : StableNodalCurve g n}
    {Cs : ∀ v, StableNodalCurve (gs v) (ns v)} (h : C.IsGluing Cs joins leg)
    (h0 : ∀ v, (Cs v).nodes = 0) : C.nodes ≤ joins.ncard := by
  obtain ⟨-, i, -, -, hn, -⟩ := h
  have hempty : ∀ v, (Cs v).nodePairs = ∅ := fun v => by
    have : IsEmpty (Fin (Cs v).nodes) := by
      rw [h0 v]
      infer_instance
    exact range_eq_empty _
  simp only [hempty, image_empty, iUnion_empty, empty_union] at hn
  rw [← ncard_nodePairs C, hn]
  exact ncard_image_le (toFinite joins)

/-- **The form of the node which is not joined.** -/
theorem exists_form_of_gluingLift [Fintype ι] {N : ℕ}
    {c : OrbifoldChart d (StableNodalCurve.Moduli g n)} {ℓ : Fin N → (Fin d → ℂ) →L[ℂ] ℂ}
    {Ns : ι → ℕ} {c' : ∀ v, OrbifoldChart (d' v) (StableNodalCurve.Moduli (gs v) (ns v))}
    {ℓ' : ∀ v, Fin (Ns v) → (Fin (d' v) → ℂ) →L[ℂ] ℂ}
    (hnodes : ∀ x ∈ c.source, ∀ C', StableNodalCurve.Moduli.mk C' = c.toFun x →
      C'.nodes = Nat.card {k // ℓ k x = 0})
    (hnodes' : ∀ v, ∀ w ∈ (c' v).source, ∀ C', StableNodalCurve.Moduli.mk C' = (c' v).toFun w →
      C'.nodes = Nat.card {j // ℓ' v j w = 0})
    {a b : Fin N} (hne : a ≠ b) {κ : (Σ v, Fin (Ns v)) → Fin N} (hκ : Injective κ)
    (hrange : range κ = {b}) (hjoins : joins.ncard ≤ 1)
    {W : Set (Fin d → ℂ)} (hW : IsOpen W) (h0 : 0 ∈ W) (hWs : W ⊆ c.source)
    {ψ : (Fin d → ℂ) → ∀ v, Fin (d' v) → ℂ} (hψ : DifferentiableOn ℂ ψ W)
    (hψW : ∀ x ∈ W, ∀ v, ψ x v ∈ (c' v).source)
    (hlift : ∀ x ∈ W, (∀ k, k ∉ range κ → ℓ k x = 0) →
      ∃ (C' : StableNodalCurve g n) (Cs' : ∀ v, StableNodalCurve (gs v) (ns v)),
        StableNodalCurve.Moduli.mk C' = c.toFun x ∧
        (∀ v, StableNodalCurve.Moduli.mk (Cs' v) = (c' v).toFun (ψ x v)) ∧
        C'.IsGluing Cs' joins leg)
    (hder : ∀ v j u, ℓ' v j (fderiv ℂ (fun x => ψ x v) 0 u) = ℓ (κ ⟨v, j⟩) u)
    (hab : ∀ k, k = a ∨ k = b) (lX : (∀ v, Fin (d' v) → ℂ) ≃L[ℂ] (Fin e → ℂ)) :
    ∃ m : (Fin e → ℂ) →L[ℂ] ℂ,
      (∀ x ∈ W, ℓ a x = 0 → ℓ b x = 0 → m (lX (ψ x)) = 0) ∧
      ∀ u, m (fderiv ℂ (fun x => lX (ψ x)) 0 u) = ℓ b u := by
  obtain ⟨⟨v, j⟩, hvj⟩ : b ∈ range κ := hrange ▸ mem_singleton b
  have huniq : ∀ p, p = (⟨v, j⟩ : Σ w, Fin (Ns w)) := fun p =>
    hκ ((show κ p = b from (hrange ▸ mem_range_self p : κ p ∈ ({b} : Set (Fin N)))).trans hvj.symm)
  refine ⟨(ℓ' v j).comp ((ContinuousLinearMap.proj v).comp
    (lX.symm : (Fin e → ℂ) →L[ℂ] ∀ w, Fin (d' w) → ℂ)), fun x hx ha hb => ?_, fun u => ?_⟩
  · obtain ⟨C', Cs', hC', hCs', hglue⟩ := hlift x hx fun k hk => by
      rcases hab k with rfl | rfl
      exacts [ha, (hk ⟨_, hvj⟩).elim]
    by_contra hne0
    have hne0 : ℓ' v j (ψ x v) ≠ 0 := by simpa using hne0
    have h0' : ∀ w, (Cs' w).nodes = 0 := fun w => by
      rw [hnodes' w _ (hψW x hx w) _ (hCs' w), Nat.card_eq_zero]
      refine Or.inl ⟨fun ⟨i, hi⟩ => hne0 ?_⟩
      obtain ⟨rfl, hij⟩ := Sigma.mk.inj_iff.1 (huniq ⟨w, i⟩)
      obtain rfl := eq_of_heq hij
      exact hi
    have hle := (nodes_le_of_isGluing hglue h0').trans hjoins
    rw [hnodes x (hWs hx) _ hC'] at hle
    have : Subsingleton {k // ℓ k x = 0} := Finite.card_le_one_iff_subsingleton.1 hle
    exact hne (congrArg Subtype.val (Subsingleton.elim (α := {k // ℓ k x = 0}) ⟨a, ha⟩ ⟨b, hb⟩))
  · have hd : HasFDerivAt ψ (fderiv ℂ ψ 0) 0 :=
      (hψ.differentiableAt (hW.mem_nhds h0)).hasFDerivAt
    rw [← hvj, ← hder, show (fun x => lX (ψ x)) = lX ∘ ψ from rfl,
      (lX.hasFDerivAt.comp (0 : Fin d → ℂ) hd).fderiv,
      (hasFDerivAt_pi'.1 hd v).fderiv]
    simp

end StableMappingClass.Recon
