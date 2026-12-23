/-
Every order of the half-edges at the vertices of a web is reached through loose webs.
-/
import Canon.Lemmas.Skein.SLnWeb.EdgeMotion
import Canon.Lemmas.Skein.SLnWeb.VertexPassage

/-!
# The order of the half-edges at the vertices of a web

The half-edges at the vertices of an `n`-web can be dealt out anew in the directions in which they
leave, in any way, by a deformation through loose webs.

## Main result

* `Skein.IsWebParam.exists_permuted`.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {n nC nE : ℕ}
  {c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}

/-- **Every order of the half-edges is reached.**  For every permutation of the half-edges at the
vertices of a web its edges can be moved through loose webs so that in the end the half-edges leave
in the permuted directions, seen along the framing. -/
theorem IsWebParam.exists_permuted [T2Space S] (hE : Module.finrank ℝ E = 2)
    (h : IsWebParam n c e) (σ : Equiv.Perm (Fin nE × Bool))
    (hσ : ∀ x, (endFrame e (σ x)).proj = (endFrame e x).proj) :
    ∃ e', LooseMove n c e e' ∧ IsWebParam n c e' ∧
      ∀ x, (endFrame e x).proj.1 ∈ I.interior S → ∃ a r : ℝ, 0 < a ∧
        endVelocity e' x = a • endVelocity e (σ x) + r • endFraming e x := by
  obtain ⟨U, hU, hUd⟩ := (finite_range fun x => (endFrame e x).proj).t2_separation
  -- the isotopies at every vertex
  have hpk : ∀ p : S × ℝ, ∃ (B : Set (S × ℝ))
      (Ξ : Fin nE × Bool → ℝ → (S × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ, ℝ), I.prod 𝓘(ℝ, ℝ)⟯ (S × ℝ)),
      B ⊆ U p ∩ {m | m.1 ∈ I.interior S} ∧ IsClosed B ∧
      (∀ x, ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) (I.prod 𝓘(ℝ, ℝ)) ∞
        fun q : ℝ × S × ℝ => Ξ x q.1 q.2) ∧
      (∀ x m, Ξ x 0 m = m) ∧ (∀ x u, ∀ m ∉ B, Ξ x u m = m) ∧ (∀ i t, (c i t).proj ∉ B) ∧
      (∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (e j t).proj ∈ B → ∃ b, (endFrame e (j, b)).proj = p) ∧
      ∀ x, (endFrame e x).proj = p →
        (∀ u, tangentMap (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (Ξ x u) (endFrame e x) =
          endFrame e x) ∧
        (∀ y, y ≠ x → (endFrame e y).proj = p → ∀ u ∈ Icc (0 : ℝ) 1,
          ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
            Ξ x u (e x.1 t).proj = Ξ y u (e y.1 t').proj → (e x.1 t).proj = (e y.1 t').proj) ∧
        (p.1 ∈ I.interior S → ∃ a r : ℝ, 0 < a ∧
          (mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (Ξ x 1)
            (endFrame e x).proj (endVelocity e x) : E × ℝ) =
              a • endVelocity e (σ x) + r • endFraming e x) := by
    intro p
    by_cases hp : p.1 ∈ I.interior S ∧ ∃ x, (endFrame e x).proj = p
    · obtain ⟨hp, x₀, hx₀⟩ := hp
      have hint : {m : S × ℝ | m.1 ∈ I.interior S} ∈ 𝓝 p :=
        ((I.isOpen_interior (M := S) (n := ∞) (by simp)).preimage continuous_fst).mem_nhds hp
      obtain ⟨B, Ξ, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h.exists_vertexPassage hE σ hσ hp hx₀
        (Filter.inter_mem ((hU p).2.mem_nhds (hU p).1) hint)
      exact ⟨B, Ξ, h1, h2, h3, h4, h5, h6, h7, fun x hx =>
        ⟨(h8 x hx).1, (h8 x hx).2.1, fun _ => (h8 x hx).2.2⟩⟩
    · refine ⟨∅, fun _ _ => Diffeomorph.refl _ _ _, empty_subset _, isClosed_empty,
        fun _ => contMDiff_snd, fun _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ h => h,
        fun _ _ _ h => absurd h (notMem_empty _), fun x hx => ⟨fun u => ?_,
          fun _ _ _ _ _ _ _ _ _ h => h, fun hp' => absurd ⟨hp', x, hx⟩ hp⟩⟩
      rw [Diffeomorph.coe_refl, tangentMap_id]
      rfl
  choose B Ξ hBU hBcl hΞs hΞ0 hΞB hcB heB hΞ using hpk
  let ξ : Fin nE × Bool → ℝ → (S × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ, ℝ), I.prod 𝓘(ℝ, ℝ)⟯ (S × ℝ) := fun x =>
    Ξ (endFrame e x).proj x
  let A : Fin nE × Bool → Set (S × ℝ) := fun x => B (endFrame e x).proj
  have hne : ∀ j, (endFrame e (j, false)).proj ≠ (endFrame e (j, true)).proj := fun j heq => by
    rcases h.2.2.2.2.1 j j 0 (left_mem_Icc.2 zero_le_one) 1 (right_mem_Icc.2 zero_le_one) heq with
      h' | h'
    · exact zero_ne_one h'.2
    · exact absurd (((h.2.2.2.2.2.2.2 (j, false) h'.2.2).2 (j, true) heq.symm).1) (by simp)
  have hne' : ∀ x : Fin nE × Bool, (endFrame e x).proj ≠ (endFrame e (x.1, !x.2)).proj := by
    rintro ⟨j, _ | _⟩
    · exact hne j
    · exact (hne j).symm
  have hdisj : ∀ x y, (endFrame e x).proj ≠ (endFrame e y).proj → ∀ m ∈ A x, m ∉ A y :=
    fun x y hxy m hx hy => disjoint_left.1 (hUd ⟨x, rfl⟩ ⟨y, rfl⟩ hxy) (hBU _ hx).1 (hBU _ hy).1
  have hpres : ∀ x y u m, ξ x u m ∈ A y ↔ m ∈ A y := by
    have h1 : ∀ x u m, ξ x u m ∈ A x ↔ m ∈ A x := fun x u m => by
      refine ⟨fun hm => ?_, fun hm => ?_⟩
      · by_contra hn
        have h2 : ξ x u m = m := hΞB _ _ _ _ hn
        rw [h2] at hm
        exact hn hm
      · by_contra hn
        have h2 : ξ x u m = m := (ξ x u).injective (hΞB _ _ _ _ hn)
        rw [h2] at hn
        exact hn hm
    intro x y u m
    by_cases hxy : (endFrame e x).proj = (endFrame e y).proj
    · have hA : A y = A x := by
        show B _ = B _
        rw [hxy]
      rw [hA, h1]
    · by_cases hm : m ∈ A x
      · exact ⟨fun h' => absurd h' (hdisj x y hxy _ ((h1 x u m).2 hm)),
          fun h' => absurd h' (hdisj x y hxy _ hm)⟩
      · have h2 : ξ x u m = m := hΞB _ _ _ _ hm
        rw [h2]
  -- the isotopy of an edge
  let Ψ : ℝ → Fin nE → (S × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ, ℝ), I.prod 𝓘(ℝ, ℝ)⟯ (S × ℝ) := fun u j =>
    (ξ (j, true) u).trans (ξ (j, false) u)
  have hΨ : ∀ x u, ∀ m ∉ A (x.1, !x.2), Ψ u x.1 m = ξ x u m := by
    rintro ⟨j, _ | _⟩ u m hm
    · show ξ (j, false) u (ξ (j, true) u m) = ξ (j, false) u m
      have h2 : ξ (j, true) u m = m := hΞB _ _ _ _ hm
      rw [h2]
    · show ξ (j, false) u (ξ (j, true) u m) = ξ (j, true) u m
      exact hΞB _ _ _ _ fun h' => hm ((hpres _ _ _ _).1 h')
  have hΨΞ : ∀ x y u, (endFrame e x).proj = (endFrame e y).proj → ∀ m ∈ A y,
      Ψ u x.1 m = Ξ (endFrame e y).proj x u m := fun x y u hxy m hm => by
    rw [hΨ x u m (hdisj y (x.1, !x.2) (hxy ▸ hne' x) m hm), ← hxy]
  have hΨpres : ∀ j y u m, Ψ u j m ∈ A y ↔ m ∈ A y := fun j y u m =>
    (hpres _ _ _ _).trans (hpres _ _ _ _)
  have hout : ∀ j u m, (∀ y, m ∉ A y) → Ψ u j m = m := fun j u m hm =>
    (hΨ (j, false) u m (hm _)).trans (hΞB _ _ _ _ (hm _))
  have hgerm : ∀ x u, Ψ u x.1 =ᶠ[𝓝 (endFrame e x).proj] ξ x u := fun x u => by
    filter_upwards [(hBcl (endFrame e (x.1, !x.2)).proj).isOpen_compl.mem_nhds fun hm =>
      disjoint_left.1 (hUd ⟨x, rfl⟩ ⟨(x.1, !x.2), rfl⟩ (hne' x)) (hU _).1 (hBU _ hm).1] with m hm
    exact hΨ x u m hm
  have hend : ∀ u x, tangentMap (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (Ψ u x.1) (endFrame e x) =
      endFrame e x := fun u x =>
    (tangentMap_congr (hgerm x u)).trans ((hΞ _ x rfl).1 u)
  have hfix : ∀ u j, ∀ m : S × ℝ, m.1 ∈ I.boundary S → Ψ u j m = m := fun u j m hm => by
    refine hout j u m fun y hy => ?_
    rw [← I.compl_interior] at hm
    exact hm (hBU _ hy).2
  have hloose : ∀ u ∈ Icc (0 : ℝ) 1, IsLooseWebParam n c
      fun j t => tangentMap (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (Ψ u j) (e j t) := fun u hu => by
    refine (isWebParam_iff_isLooseWebParam.1 h).1.tangentMap_edges (Ψ u) (hfix u) (hend u)
      (fun i j t t' ht' heq => ?_) fun j j' hj t ht t' ht' heq => ?_
    · by_cases hm : ∃ y, (e j t').proj ∈ A y
      · obtain ⟨y, hy⟩ := hm
        exact hcB _ i t (heq ▸ (hΨpres j y u _).2 hy)
      · rw [hout j u _ (not_exists.1 hm)] at heq
        exact h.2.2.2.1 i j t t' ht' heq
    · by_cases hm : ∃ y, (e j t).proj ∈ A y
      · obtain ⟨y, hy⟩ := hm
        have hy' : (e j' t').proj ∈ A y := (hΨpres j' y u _).1 (heq ▸ (hΨpres j y u _).2 hy)
        obtain ⟨b, hb⟩ := heB _ j t ht hy
        obtain ⟨b', hb'⟩ := heB _ j' t' ht' hy'
        rw [hΨΞ (j, b) y u hb _ hy, hΨΞ (j', b') y u hb' _ hy'] at heq
        exact (hΞ _ (j, b) hb).2.1 (j', b') (fun h' => hj (congrArg Prod.fst h').symm) hb' u hu
          t ht t' ht' heq
      · have hm' : ∀ y, (e j' t').proj ∉ A y := fun y hy => not_exists.1 hm y
          ((hΨpres j y u _).1 (heq ▸ (hΨpres j' y u _).2 hy))
        rwa [hout j u _ (not_exists.1 hm), hout j' u _ hm'] at heq
  have hI : UniqueMDiffOn 𝓘(ℝ, ℝ) (Icc (0 : ℝ) 1) :=
    uniqueMDiffOn_iff_uniqueDiffOn.2 (uniqueDiffOn_Icc zero_lt_one)
  have hvel : ∀ x, (endFrame e x).proj.1 ∈ I.interior S → ∃ a r : ℝ, 0 < a ∧
      endVelocity (fun j t => tangentMap (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (Ψ 1 j) (e j t)) x =
        a • endVelocity e (σ x) + r • endFraming e x := fun x hx => by
    obtain ⟨a, r, ha, heq⟩ := (hΞ _ x rfl).2.2 hx
    refine ⟨a, r, ha, ?_⟩
    have hx2 : endTime x.2 ∈ Icc (0 : ℝ) 1 := by cases x.2 <;> simp [endTime]
    rw [← heq]
    refine (curveVelocity_tangentMap ((Ψ 1 x.1).mdifferentiable (by simp) _)
      (((h.2.1 x.1).1.1 _ hx2).mdifferentiableWithinAt (by simp)) (hI _ hx2)).trans ?_
    exact congrArg (fun L : (E × ℝ) →L[ℝ] E × ℝ => L (endVelocity e x)) (hgerm x 1).mfderiv_eq
  have hΨs : ∀ j, ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) (I.prod 𝓘(ℝ, ℝ)) ∞
      fun q : ℝ × S × ℝ => Ψ q.1 j q.2 := fun j =>
    (hΞs _ (j, false)).comp (contMDiff_fst.prodMk (hΞs _ (j, true)))
  refine ⟨_, ⟨fun u j t => tangentMap (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (Ψ u j) (e j t),
    fun j => ⟨?_, ?_⟩, ?_, rfl, fun u hu => ⟨hloose u hu, hend u⟩⟩,
    isWebParam_iff_isLooseWebParam.2 ⟨hloose 1 (right_mem_Icc.2 zero_le_one),
      fun x hx y hxy hyx a r ha heq => ?_⟩, hvel⟩
  · refine (hΨs j).comp_contMDiffOn (f := fun p : ℝ × ℝ => (p.1, (e j p.2).proj)) ?_
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact contMDiffOn_fst.prodMk ((h.2.1 j).1.1.comp contMDiffOn_snd fun q hq => hq.2)
  · exact (continuous_tangentMap_family (Ψ := fun u x => Ψ u j x) (hΨs j)).comp_continuousOn
      (continuousOn_fst.prodMk ((h.2.1 j).1.2.1.comp continuousOn_snd fun q hq => hq.2))
  · funext j t
    have hid : (Ψ 0 j : S × ℝ → S × ℝ) = id := funext fun m => by
      show Ξ _ (j, false) 0 (Ξ _ (j, true) 0 m) = m
      rw [hΞ0, hΞ0]
    show tangentMap (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (Ψ 0 j) (e j t) = e j t
    rw [hid, tangentMap_id]
    rfl
  · have hfr : ∀ z, endFraming
        (fun j t => tangentMap (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (Ψ 1 j) (e j t)) z =
          endFraming e z := fun z => by
      show ((tangentMap (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (Ψ 1 z.1) (endFrame e z)).2 : E × ℝ) = _
      rw [hend]
      rfl
    change (tangentMap (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (Ψ 1 x.1) (endFrame e x)).proj.1 ∈ _ at hx
    change (tangentMap (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (Ψ 1 y.1) (endFrame e y)).proj =
      (tangentMap (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (Ψ 1 x.1) (endFrame e x)).proj at hxy
    rw [hend] at hx
    rw [hend, hend] at hxy
    have hframe : ∀ z, (endFrame e z).proj = (endFrame e x).proj →
        endFraming e z = endFraming e x := fun z hz => by
      unfold endFraming
      rw [((h.2.2.2.2.2.2.2 x hx).2 z hz).2.1]
    obtain ⟨a₁, r₁, ha₁, h₁⟩ := hvel x hx
    obtain ⟨a₂, r₂, ha₂, h₂⟩ := hvel y (hxy ▸ hx)
    rw [h₁, h₂, hfr, hframe y hxy] at heq
    have hσx : (endFrame e (σ x)).proj.1 ∈ I.interior S := by rwa [hσ]
    refine (((h.2.2.2.2.2.2.2 (σ x) hσx).2 (σ y) (by rw [hσ, hσ, hxy])).2.2).resolve_left
      (fun h' => hyx (σ.injective h')) (a₂⁻¹ * (a * a₁)) (a₂⁻¹ * (a * r₁ + r - r₂))
      (by positivity) ?_
    rw [hframe (σ x) (hσ x)]
    refine smul_right_injective (E × ℝ) ha₂.ne' ?_
    show a₂ • endVelocity e (σ y) = a₂ • _
    rw [eq_sub_of_add_eq heq, mul_smul a₂⁻¹, mul_smul a₂⁻¹, ← smul_add, smul_inv_smul₀ ha₂.ne']
    module

end Skein
