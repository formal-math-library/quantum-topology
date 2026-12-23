import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.LabellingOps

/-!
# Changing a labelling inside a region

A surgery changes a subset only inside a compact part of a region in which all paths with common
ends are homotopic. The labels then extend: a point in the region takes the label of a reference
point of the old subset, read along any path of the region.
-/

noncomputable section

open Set Topology

namespace Canon

variable {M : Type*} [TopologicalSpace M] {x₀ : M} {V : Type*}
  {act : FundamentalGroup M x₀ → V → V}

/-- A labelling of `W` gives one of a subset `W'` that differs from `W` only in a closed part `K`
of an open region `Ω` in which paths with common ends are homotopic, when each point of `W'` in
the region has a reference point in `W`, locally constant up to paths in `W` and the region and
joined to the point itself where nothing has changed. -/
theorem Labelling.exists_modify {W W' Ω K : Set M} (L : Labelling act W) (hK : IsClosed K)
    (hKΩ : K ⊆ Ω) (hΩo : IsOpen Ω) (hΩ : IsPathConnected Ω)
    (hhom : ∀ (x y : M) (η η' : Path x y),
      (∀ t, η t ∈ Ω) → (∀ t, η' t ∈ Ω) → η.Homotopic η')
    (hWW : W' \ K = W \ K) (ref : M → M) (href : ∀ x ∈ W' ∩ Ω, ref x ∈ W ∩ Ω)
    (hloc : ∀ x ∈ W' ∩ Ω, ∃ O ∈ 𝓝 x, ∀ y ∈ O ∩ (W' ∩ Ω), JoinedIn (W ∩ Ω) (ref y) (ref x))
    (hagree : ∀ x ∈ (W ∩ Ω) \ K, JoinedIn (W ∩ Ω) x (ref x)) :
    ∃ L' : Labelling act W', ∀ (x : M) (hx' : x ∈ W') (hx : x ∈ W), x ∉ K →
      ∀ p, L'.toFun x hx' p = L.toFun x hx p := by
  classical
  have hWK : ∀ x, x ∈ W' → x ∉ K → x ∈ W := fun x hx hxK => (hWW ▸ ⟨hx, hxK⟩ : x ∈ W \ K).1
  let route : ∀ x, x ∈ W' → x ∈ Ω → Path x (ref x) := fun x hx hxΩ =>
    (hΩ.joinedIn x hxΩ (ref x) (href x ⟨hx, hxΩ⟩).2).somePath
  let f : ∀ x ∈ W', Path.Homotopic.Quotient x₀ x → V := fun x hx p =>
    if hxΩ : x ∈ Ω then L.toFun (ref x) (href x ⟨hx, hxΩ⟩).1 (p.trans (.mk (route x hx hxΩ)))
    else L.toFun x (hWK x hx fun h => hxΩ (hKΩ h)) p
  -- the label can be read along any path of the region
  have key : ∀ (x : M) (hx : x ∈ W') (hxΩ : x ∈ Ω) (r : M) (hr : r ∈ W ∩ Ω)
      (p : Path.Homotopic.Quotient x₀ x) (η : Path x r), (∀ t, η t ∈ Ω) →
      JoinedIn (W ∩ Ω) r (ref x) → f x hx p = L.toFun r hr.1 (p.trans (.mk η)) := by
    intro x hx hxΩ r hr p η hη hj
    simp only [f, dif_pos hxΩ]
    rw [← L.map_path r (ref x) hr.1 (href x ⟨hx, hxΩ⟩).1 (p.trans (.mk η)) hj.somePath
      fun t => (hj.somePath_mem t).1]
    congr 1
    rw [Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.mk_trans]
    refine congrArg _ (Path.Homotopic.Quotient.eq.mpr (hhom _ _ _ _
      (fun t => (hΩ.joinedIn x hxΩ (ref x) (href x ⟨hx, hxΩ⟩).2).somePath_mem t) fun t => ?_))
    obtain ⟨s, hs⟩ | ⟨s, hs⟩ : (η.trans hj.somePath) t ∈ range η ∪ range hj.somePath :=
      Path.trans_range η hj.somePath ▸ mem_range_self t
    · exact hs ▸ hη s
    · exact hs ▸ (hj.somePath_mem s).2
  -- away from the changed part nothing changes
  have hold : ∀ (x : M) (hx : x ∈ W') (hxK : x ∉ K) (p : Path.Homotopic.Quotient x₀ x),
      f x hx p = L.toFun x (hWK x hx hxK) p := by
    intro x hx hxK p
    by_cases hxΩ : x ∈ Ω
    · rw [key x hx hxΩ x ⟨hWK x hx hxK, hxΩ⟩ p (Path.refl x) (fun _ => hxΩ)
        (hagree x ⟨⟨hWK x hx hxK, hxΩ⟩, hxK⟩), Path.Homotopic.Quotient.mk_refl,
        Path.Homotopic.Quotient.trans_refl]
    · simp only [f, dif_neg hxΩ]
  have hlocal : ∀ x ∈ W', ∃ O ∈ 𝓝 x, ∀ (y z : M) (hy : y ∈ W') (hz : z ∈ W')
      (p : Path.Homotopic.Quotient x₀ y) (η : Path y z),
      (∀ t, η t ∈ O ∩ W') → f z hz (p.trans (.mk η)) = f y hy p := by
    intro x hx
    by_cases hxΩ : x ∈ Ω
    · obtain ⟨O, hO, hOj⟩ := hloc x ⟨hx, hxΩ⟩
      refine ⟨O ∩ Ω, Filter.inter_mem hO (hΩo.mem_nhds hxΩ), fun y z hy hz p η hη => ?_⟩
      have hy' : y ∈ O ∧ y ∈ Ω := η.source ▸ (hη 0).1
      have hz' : z ∈ O ∧ z ∈ Ω := η.target ▸ (hη 1).1
      have hj := hΩ.joinedIn z hz'.2 (ref x) (href x ⟨hx, hxΩ⟩).2
      rw [key z hz hz'.2 (ref x) (href x ⟨hx, hxΩ⟩) _ hj.somePath hj.somePath_mem
          (hOj z ⟨hz'.1, hz, hz'.2⟩).symm,
        key y hy hy'.2 (ref x) (href x ⟨hx, hxΩ⟩) p (η.trans hj.somePath) (fun t => ?_)
          (hOj y ⟨hy'.1, hy, hy'.2⟩).symm]
      · rw [Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.mk_trans]
      · obtain ⟨s, hs⟩ | ⟨s, hs⟩ : (η.trans hj.somePath) t ∈ range η ∪ range hj.somePath :=
          Path.trans_range η hj.somePath ▸ mem_range_self t
        · exact hs ▸ (hη s).1.2
        · exact hs ▸ hj.somePath_mem s
    · refine ⟨Kᶜ, hK.isOpen_compl.mem_nhds fun h => hxΩ (hKΩ h), fun y z hy hz p η hη => ?_⟩
      rw [hold y hy (η.source ▸ (hη 0).1), hold z hz (η.target ▸ (hη 1).1)]
      exact L.map_path y z _ _ p η fun t => hWK _ (hη t).2 (hη t).1
  refine ⟨Labelling.ofLocal f (fun x hx g p => ?_) hlocal, fun x hx' _ hxK p => hold x hx' hxK p⟩
  by_cases hxΩ : x ∈ Ω
  · simp only [f, dif_pos hxΩ]
    rw [Path.Homotopic.Quotient.trans_assoc]
    exact L.map_loop _ _ g _
  · simp only [f, dif_neg hxΩ]
    exact L.map_loop _ _ g _

/-- The changed subset has a labelling. -/
theorem Labelling.nonempty_modify {W W' Ω K : Set M} (L : Labelling act W) (hK : IsClosed K)
    (hKΩ : K ⊆ Ω) (hΩo : IsOpen Ω) (hΩ : IsPathConnected Ω)
    (hhom : ∀ (x y : M) (η η' : Path x y),
      (∀ t, η t ∈ Ω) → (∀ t, η' t ∈ Ω) → η.Homotopic η')
    (hWW : W' \ K = W \ K) (ref : M → M) (href : ∀ x ∈ W' ∩ Ω, ref x ∈ W ∩ Ω)
    (hloc : ∀ x ∈ W' ∩ Ω, ∃ O ∈ 𝓝 x, ∀ y ∈ O ∩ (W' ∩ Ω), JoinedIn (W ∩ Ω) (ref y) (ref x))
    (hagree : ∀ x ∈ (W ∩ Ω) \ K, JoinedIn (W ∩ Ω) x (ref x)) :
    Nonempty (Labelling act W') :=
  ⟨(L.exists_modify hK hKΩ hΩo hΩ hhom hWW ref href hloc hagree).choose⟩

end Canon

end
