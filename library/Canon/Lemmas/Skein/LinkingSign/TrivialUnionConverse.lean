/-
Removing a trivial framed knot from a framed link with a linking transport.
-/
import Canon.Lemmas.Skein.LinkingSign.CoreTubes
import Canon.Lemmas.Skein.LinkingSign.TrivialUnion

/-!
# Removing a trivial component from a link with a linking transport

Let `φ` be an oriented coordinate ball of an oriented Hausdorff three-manifold and `b` a family
of bands which misses the image of the standard ball.  A linking transport of `b` together with
the image of the flat band gives a linking transport of `b`: its product with the disc transport
extends over the centre line of the flat band, since both factors do not, and the extension
does not extend over any centre line of `b`, since the disc transport does.

## Main results

* `Skein.IsOrientedBall.exists_isLinkingTransport_of_append`: the statement above.
* `Skein.IsTrivialUnion.exists_isLinkingTransport_symm`: if the union of a framed link `L` with
  a trivial framed knot has a family of bands with a linking transport, then so has `L`, given
  that linking transports move between the families of bands of one band set.
-/

open Set

open scoped Manifold ContDiff

noncomputable section

namespace Skein

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {φ : EuclideanSpace ℝ (Fin 3) → M}

/-- **Removing the trivial component.**  Let `φ` be an oriented coordinate ball of an oriented
Hausdorff three-manifold and `b` a family of bands which misses the image of the standard ball.
If `b` together with the image of the flat band has a linking transport, then `b` has a linking
transport. -/
theorem IsOrientedBall.exists_isLinkingTransport_of_append [T2Space M]
    (hφ : IsOrientedBall o φ) (hE : Module.finrank ℝ E = 3) {n : ℕ} {b : Fin n → ℝ × ℝ → M}
    (hd : Disjoint (φ '' standardBall) (bandSet b))
    (happ : IsBandFamily I (Fin.append (fun _ : Fin 1 => fun q => φ (tiltedBand 0 q)) b))
    {τ' : PathTransport
      ↥(coreSet (Fin.append (fun _ : Fin 1 => fun q => φ (tiltedBand 0 q)) b))ᶜ ℤˣ}
    (hτ' : IsLinkingTransport (Fin.append (fun _ : Fin 1 => fun q => φ (tiltedBand 0 q)) b) τ') :
    ∃ τ : PathTransport ↥(coreSet b)ᶜ ℤˣ, IsLinkingTransport b τ := by
  have hcore : coreSet b ⊆ bandSet b := fun _ ⟨i, s, h⟩ => ⟨i, s, 0, by simp, h⟩
  have hball : φ '' openStandardBall ⊆ (coreSet b)ᶜ := fun _ hx hx' =>
    Set.disjoint_left.1 hd (image_mono openStandardBall_subset_standardBall hx) (hcore hx')
  obtain ⟨ν, h, hdν, -, hν⟩ := happ.exists_isTubeMap_cores o hE isOpen_univ (subset_univ _)
  have hST := compl_subset_compl.2 (coreSetOff_subset_coreSet
    (Fin.append (fun _ : Fin 1 => fun q => φ (tiltedBand 0 q)) b) (Fin.castAdd n 0))
  have hoff : ∀ x, x ∈ coreSetOff (Fin.append (fun _ : Fin 1 => fun q => φ (tiltedBand 0 q)) b)
      (Fin.castAdd n 0) → x ∈ coreSet b := fun x hx =>
    (mem_coreSetOff_append_castAdd hx).elim
      (fun ⟨j, _, hj, _⟩ => absurd (Subsingleton.elim j 0) hj) id
  -- the disc transport does not extend over the centre line of the flat band
  have hfct : ¬∃ ρ : PathTransport ↥(coreSetOff
      (Fin.append (fun _ : Fin 1 => fun q => φ (tiltedBand 0 q)) b) (Fin.castAdd n 0))ᶜ ℤˣ,
      ρ.comap ⟨inclusion hST, continuous_inclusion hST⟩ =
        hφ.flatCircleTransport.comap (coreComplAppendLeft _ b) := by
    rintro ⟨ρ, hρ⟩
    have hS : (coreSet (Fin.append (fun _ : Fin 1 => fun q => φ (tiltedBand 0 q)) b))ᶜ ⊆
        (φ '' flatAnnulusCore)ᶜ := compl_subset_compl.2 (by
      rw [coreSet_append, coreSet_comp_tiltedBand]
      exact subset_union_left)
    have hS' : φ '' (openStandardBall \ flatAnnulusCore) ⊆
        (coreSet (Fin.append (fun _ : Fin 1 => fun q => φ (tiltedBand 0 q)) b))ᶜ := by
      rintro _ ⟨p, ⟨hp, hpc⟩, rfl⟩ hx
      rw [coreSet_append, coreSet_comp_tiltedBand] at hx
      rcases hx with ⟨q, hq, hqp⟩ | hx
      · have e : q = p := hφ.2.2 (openStandardBall_subset_standardBall
          (flatAnnulusDisc_subset_openStandardBall (flatAnnulusCore_subset_flatAnnulusDisc hq)))
          (openStandardBall_subset_standardBall hp) hqp
        exact hpc (e ▸ hq)
      · exact hball ⟨p, hp, rfl⟩ hx
    obtain ⟨x, μ, hμ, hμ1⟩ := hφ.exists_loop_discTransport_eq_neg_one hS hS'
    have h2 : (ρ.comap ⟨inclusion hST, continuous_inclusion hST⟩).toFun μ = 1 :=
      hφ.toFun_eq_one_of_forall_mem_image (fun x hx hx' => hball hx (hoff x hx')) ρ _ hμ
    rw [hρ] at h2
    have h1 : (hφ.flatCircleTransport.comap (coreComplAppendLeft _ b)).toFun μ = -1 := by
      rw [← hμ1]
      exact hφ.discTransport.toFun_congr _ _ fun _ => rfl
    rw [h1] at h2
    exact absurd h2 (by decide)
  -- so the product extends over it
  obtain ⟨ρ, hρ⟩ := PathTransport.exists_comap_inclusion_eq_mul (h (Fin.castAdd n 0))
    happ.isClosed_coreSet.isOpen_compl hST
    (IsBandFamily.range_subset_compl_coreSetOff hdν hν (Fin.castAdd n 0))
    (IsBandFamily.compl_coreSetOff_diff_eq hdν hν (Fin.castAdd n 0)) τ' _
    (hτ' (Fin.castAdd n 0)) hfct
  have hbT : (coreSet b)ᶜ ⊆ (coreSetOff
      (Fin.append (fun _ : Fin 1 => fun q => φ (tiltedBand 0 q)) b) (Fin.castAdd n 0))ᶜ :=
    compl_subset_compl.2 hoff
  refine ⟨ρ.comap ⟨inclusion hbT, continuous_inclusion hbT⟩, fun j ⟨ρ₂, hρ₂⟩ =>
    hτ' (Fin.natAdd 1 j) ?_⟩
  -- an extension over a centre line of `b` would give one of the given transport
  have h1 := compl_subset_compl.2 (coreSetOff_subset_coreSetOff_append_natAdd
    (fun _ : Fin 1 => fun q => φ (tiltedBand 0 q)) b j)
  have h2 := compl_subset_compl.2 (coreSet_subset_coreSetOff_append_natAdd
    (fun _ : Fin 1 => fun q => φ (tiltedBand 0 q)) b j)
  refine ⟨(ρ₂.comap ⟨inclusion h1, continuous_inclusion h1⟩).mul
    (hφ.flatCircleTransport.comap ⟨inclusion h2, continuous_inclusion h2⟩), ?_⟩
  refine (PathTransport.comap_inclusion_eq_iff
    (compl_subset_compl.2 (coreSetOff_subset_coreSet _ _)) _ _).2 fun {x y} p hp => ?_
  have hpb : ∀ t, p t ∈ (coreSet b)ᶜ := fun t hx => hp t (by
    rw [coreSet_append]
    exact Or.inr hx)
  have hpc : ∀ t, p t ∈ (coreSet fun _ : Fin 1 => fun q => φ (tiltedBand 0 q))ᶜ := fun t hx =>
    hp t (by
      rw [coreSet_append]
      exact Or.inl hx)
  have e1 := (PathTransport.comap_inclusion_eq_iff
    (compl_subset_compl.2 (coreSetOff_subset_coreSet b j)) ρ₂ _).1 hρ₂ p hpb
  have e2 := (PathTransport.comap_inclusion_eq_iff hST ρ _).1 hρ p hp
  have e3 : (τ'.mul (hφ.flatCircleTransport.comap (coreComplAppendLeft _ b))).toFun
      (p.subtypeMk hp) = τ'.toFun (p.subtypeMk hp) *
        hφ.flatCircleTransport.toFun (p.subtypeMk hpc) :=
    congrArg (fun a : ℤˣ => τ'.toFun (p.subtypeMk hp) * a)
      (hφ.flatCircleTransport.toFun_congr _ _ fun _ => rfl)
  calc ((ρ₂.comap ⟨inclusion h1, continuous_inclusion h1⟩).mul
        (hφ.flatCircleTransport.comap ⟨inclusion h2, continuous_inclusion h2⟩)).toFun
          (p.subtypeMk fun t =>
            compl_subset_compl.2 (coreSetOff_subset_coreSet _ _) (hp t))
      = ρ₂.toFun (p.subtypeMk fun t =>
            compl_subset_compl.2 (coreSetOff_subset_coreSet b j) (hpb t)) *
          hφ.flatCircleTransport.toFun (p.subtypeMk hpc) :=
        congrArg₂ (fun a c : ℤˣ => a * c) (ρ₂.toFun_congr _ _ fun _ => rfl)
          (hφ.flatCircleTransport.toFun_congr _ _ fun _ => rfl)
    _ = ρ.toFun (p.subtypeMk fun t => hST (hp t)) *
          hφ.flatCircleTransport.toFun (p.subtypeMk hpc) := by
        rw [e1]
        exact congrArg (fun a : ℤˣ => a * hφ.flatCircleTransport.toFun (p.subtypeMk hpc))
          (ρ.toFun_congr _ _ fun _ => rfl)
    _ = τ'.toFun (p.subtypeMk hp) := by
        rw [e2, e3, mul_assoc, Int.units_mul_self, mul_one]

/-- **Removing a trivial framed knot.**  Suppose that a linking transport of a family of bands
can be moved to every other family of bands with the same band set.  If `L'` is the union of
the framed link `L` of an oriented Hausdorff three-manifold and a trivial framed knot, and `L'`
is swept out by a family of bands which has a linking transport, then so is `L`. -/
theorem IsTrivialUnion.exists_isLinkingTransport_symm [T2Space M]
    (hE : Module.finrank ℝ E = 3)
    (hmove : ∀ (n n' : ℕ) (b : Fin n → ℝ × ℝ → M) (b' : Fin n' → ℝ × ℝ → M),
      IsBandFamily I b → IsBandFamily I b' → bandSet b = bandSet b' →
      ∀ τ : PathTransport ↥(coreSet b)ᶜ ℤˣ, IsLinkingTransport b τ →
        ∃ τ' : PathTransport ↥(coreSet b')ᶜ ℤˣ, IsLinkingTransport b' τ')
    {L L' : FramedLink I M} (h : IsTrivialUnion o L L')
    (hex : ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → M) (_ : IsBandFamily I b)
      (τ : PathTransport ↥(coreSet b)ᶜ ℤˣ), (L' : Set M) = bandSet b ∧ IsLinkingTransport b τ) :
    ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → M) (_ : IsBandFamily I b)
      (τ : PathTransport ↥(coreSet b)ᶜ ℤˣ), (L : Set M) = bandSet b ∧ IsLinkingTransport b τ := by
  obtain ⟨φ, hφ, hd, hL'⟩ := h
  obtain ⟨n, b, hb, hLb'⟩ := L.exists_bands
  have hLb : (L : Set M) = bandSet b := hLb'
  obtain ⟨n₂, b₂, hb₂, τ₂, hL'b₂, hτ₂⟩ := hex
  rw [hLb] at hd hL'
  have hc := SkeinModule.isBandFamily_comp_tiltedBand hφ 0
  have hset : bandSet (fun _ : Fin 1 => fun q => φ (tiltedBand 0 q)) = φ '' standardAnnulus := by
    rw [bandSet_comp φ fun _ : Fin 1 => tiltedBand 0, bandSet_tiltedBand_zero]
  have hsub : bandSet (fun _ : Fin 1 => fun q => φ (tiltedBand 0 q)) ⊆ φ '' standardBall := by
    rintro x ⟨-, s, t, ht, rfl⟩
    exact Set.mem_image_of_mem φ (tiltedBand_mem_standardBall 0 ht)
  have happ := hc.append hb (hd.mono_left hsub)
  have hsets : bandSet b₂ =
      bandSet (Fin.append (fun _ : Fin 1 => fun q => φ (tiltedBand 0 q)) b) := by
    rw [← hL'b₂, hL', bandSet_append, hset, Set.union_comm]
  obtain ⟨τ', hτ'⟩ := hmove _ _ b₂ _ hb₂ happ hsets τ₂ hτ₂
  obtain ⟨τ, hτ⟩ := hφ.exists_isLinkingTransport_of_append hE hd happ hτ'
  exact ⟨n, b, hb, τ, hLb, hτ⟩

end Skein
