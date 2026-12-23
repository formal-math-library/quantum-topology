import Canon.Lemmas.FoundationalLemmas.SphereLSpectrum.Suspension
import Canon.Lemmas.HomotopyGroup.OnePointCollapse
import Canon.Lemmas.HomotopyGroup.SphereSelfMap
import Canon.Lemmas.Spectrum.InclusionSpectrification

/-!
# The zeroth stable stem

Over a universe the sphere spectrum, the spectrification of the prespectrum `V ↦ S^V`, has the
homotopy group `π_0 S = ℤ`: for `V` of dimension `k ≥ 1` the unit `S^V → S_V` is a free generator of
`π_k (S_V)`.

## Main results

* `CoordinateFree.isInclusion_spherePrespectrum`: the adjoint structure maps of the sphere
  prespectrum are closed embeddings.
* `CoordinateFree.bijective_zpow_sphereUnit`,
  `CoordinateFree.exists_bijective_zpow_homotopyGroup`: `π_0 S = ℤ`.
-/

universe u

open CategoryTheory OnePoint Topology Module
open scoped unitInterval Topology.Homotopy
open DeltaGeneratedQuillen (piMap loopMap piMap_zpow)
open FoundationalLemmas.SphereLSpectrum (spherePrespectrum levelAdd)

noncomputable section

namespace CoordinateFree

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {A : IndexingSet U}

/-- The adjoint structure maps `S^V → Ω^{W − V} S^W` are closed embeddings. -/
theorem isInclusion_spherePrespectrum : (spherePrespectrum A).IsInclusion where
  t1Space V := inferInstanceAs (T1Space (OnePoint ↥V.1))
  isClosedEmbedding V W h := by
    have : CompactSpace ((spherePrespectrum A).space V) :=
      inferInstanceAs (CompactSpace (OnePoint ↥V.1))
    have : T2Space ((spherePrespectrum A).space W) := inferInstanceAs (T2Space (OnePoint ↥W.1))
    refine (ContinuousMap.continuous _).isClosedEmbedding fun x y e => ?_
    have e₀ (z : OnePoint ↥V.1) : join (levelAdd V W h) (z, OnePoint.some 0) =
        OnePoint.map (Submodule.inclusion h) z := by
      induction z using OnePoint.rec with
      | infty => rfl
      | coe v => exact congrArg OnePoint.some (Subtype.ext (add_zero (v : U)))
    have e₁ : OnePoint.map (Submodule.inclusion h) x = OnePoint.map (Submodule.inclusion h) y :=
      (e₀ x).symm.trans ((congrArg (fun φ : (spherePrespectrum A).Loop V.1 W =>
        φ.1 (OnePoint.some 0)) e).trans (e₀ y))
    exact Option.map_injective (Submodule.inclusion_injective h) e₁

/-- The cube `(s, t) ↦ ℓ s + c t` made from collapse loops of `S^V` and `S^{W − V}` is a collapse
loop of `S^W`. -/
theorem isCollapse_evalAlong {V W : A} (h : V.1 ≤ W.1) {d m : ℕ}
    {ℓ : Ω^ (Fin (d + 1)) (OnePoint ↥V.1) ∞} (hℓ : GenLoop.IsCollapse ℓ)
    {c : Ω^ (Fin (m + 1)) (OnePoint ↥(W.1 ⊓ V.1ᗮ)) ∞} (hc : GenLoop.IsCollapse c) :
    GenLoop.IsCollapse (GenLoop.evalAlong c
      (loopMap ((spherePrespectrum A).adjoint V W h) ((spherePrespectrum A).adjoint_base V W h)
        (d + 1) ℓ)) := by
  have hb (u : Fin (d + 1 + (m + 1)) → I)
      (h : ℓ (fun i => u (Fin.castAdd (m + 1) i)) = ∞ ∨ c (fun j => u (Fin.natAdd (d + 1) j)) = ∞) :
      u ∈ Cube.boundary (Fin (d + 1 + (m + 1))) := by
    obtain h | h := h
    exacts [let ⟨i, hi⟩ := hℓ.mem_boundary h; ⟨_, hi⟩, let ⟨j, hj⟩ := hc.mem_boundary h; ⟨_, hj⟩]
  refine ⟨fun y => ?_, fun u u' e => ?_⟩
  · obtain ⟨⟨x, z⟩, hy⟩ := join_surjective (levelAdd V W h) y
    obtain ⟨a, rfl⟩ := hℓ.surjective x
    obtain ⟨b, rfl⟩ := hc.surjective z
    exact ⟨Fin.append a b, (GenLoop.evalAlong_append _ _ a b).trans hy⟩
  · obtain e | ⟨h₁, h₂⟩ := eq_or_wedge_of_join_eq (levelAdd V W h) e
    · obtain h₁ | h₁ := hℓ.mem_boundary_or_eq _ _ (congrArg Prod.fst e)
      · exact .inl ⟨let ⟨i, hi⟩ := h₁.1; ⟨_, hi⟩, let ⟨i, hi⟩ := h₁.2; ⟨_, hi⟩⟩
      obtain h₂ | h₂ := hc.mem_boundary_or_eq _ _ (congrArg Prod.snd e)
      · exact .inl ⟨let ⟨i, hi⟩ := h₂.1; ⟨_, hi⟩, let ⟨i, hi⟩ := h₂.2; ⟨_, hi⟩⟩
      refine .inr (funext fun i => ?_)
      induction i using Fin.addCases with
      | left i => exact congrFun h₁ i
      | right j => exact congrFun h₂ j
    · exact .inl ⟨hb u h₁, hb u' h₂⟩

/-- In a universe every member of an indexing set is smaller than another one. -/
theorem IndexingSet.exists_lt [IsUniverse U] (V : A) : ∃ W : A, V.1 < W.1 := by
  have hV : V.1 ≠ ⊤ := fun h => by
    have h₁ : Module.rank ℝ V.1 < Cardinal.aleph0 := Module.rank_lt_aleph0 ℝ V.1
    rw [h, rank_top, IsUniverse.rank_eq_aleph0] at h₁
    exact h₁.false
  obtain ⟨x, -, hx⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.2 hV)
  obtain ⟨W, hW, hle⟩ := A.exists_le (V.1 ⊔ ℝ ∙ x) inferInstance
  exact ⟨⟨W, hW⟩, lt_of_le_of_ne (le_sup_left.trans hle) fun h => hx <|
    (show V.1 = W from h) ▸ hle (Submodule.mem_sup_right (Submodule.mem_span_singleton_self x))⟩

/-- The loop `S^V → Ω^{W − V} S^W` is a free generator of its homotopy group. -/
theorem bijective_zpow_adjoint {V W : A} (h : V.1 < W.1) {d : ℕ}
    {ℓ : Ω^ (Fin (d + 1)) (OnePoint ↥V.1) ∞} (hℓ : GenLoop.IsCollapse ℓ) :
    Function.Bijective fun n : ℤ => piMap ((spherePrespectrum A).adjoint V W h.le)
      ((spherePrespectrum A).adjoint_base V W h.le) (d + 1) (GenLoop.homotopyClass ℓ) ^ n := by
  have : T2Space ((spherePrespectrum A).space W) := inferInstanceAs (T2Space (OnePoint ↥W.1))
  obtain ⟨m, hm⟩ : ∃ m, finrank ℝ ↥(W.1 ⊓ V.1ᗮ) = m + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h₀ => h.not_ge ?_
    rw [← Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection h.le, inf_comm,
      Submodule.finrank_eq_zero.1 h₀, sup_bot_eq]
  obtain ⟨c, hc, -⟩ := GenLoop.exists_isCollapse_onePoint hm
  exact GenLoop.bijective_zpow_of_evalAlong hc (isCollapse_evalAlong h.le hℓ hc)

variable (A) in
/-- The sphere spectrum on an indexing set. -/
abbrev sphereSpectrum : Spectrum.{u, u} A := Prespectrum.spectrification (spherePrespectrum A)

variable (A) in
/-- The unit `S^V → S_V` of the sphere spectrum. -/
abbrev toSphereSpectrum : spherePrespectrum A ⟶ (sphereSpectrum A).obj :=
  Prespectrum.toSpectrification (spherePrespectrum A)

/-- **The zeroth stable stem.** The unit `S^V → S_V`, for `V` of dimension `k ≥ 1`, is a free
generator of `π_k (S_V)`. -/
theorem bijective_zpow_sphereUnit [IsUniverse U] (V : A) {d : ℕ}
    {ℓ : Ω^ (Fin (d + 1)) (OnePoint ↥V.1) ∞} (hℓ : GenLoop.IsCollapse ℓ) :
    Function.Bijective fun n : ℤ => piMap ((toSphereSpectrum A).map V)
      ((toSphereSpectrum A).map_base V) (d + 1) (GenLoop.homotopyClass ℓ) ^ n := by
  let D := spherePrespectrum A
  let S := sphereSpectrum A
  let η := toSphereSpectrum A
  have hD : D.IsInclusion := isInclusion_spherePrespectrum
  let J (X : A) : C(D.Loop V.1 X, S.obj.Loop V.1 X) := Prespectrum.mapLoop η V.1 X
  have hJ (X : A) : Function.Injective (J X) :=
    (ContinuousMap.BasedMap.isClosedEmbedding_postcomp (η.map_base X)
      (hD.isClosedEmbedding_toSpectrification X)).injective
  have hJ₀ (X : A) : J X (GenLoop.constBased ∞ (D.base X)) =
      GenLoop.constBased ∞ (S.obj.base X) :=
    Subtype.ext (ContinuousMap.ext fun _ => η.map_base X)
  have hη (X : A) (h : V.1 ≤ X.1) (x : D.space V) :
      S.obj.adjoint V X h (η.map V x) = J X (D.adjoint V X h x) :=
    Subtype.ext (ContinuousMap.ext fun a => (η.map_structureMap V X h (x, a)).symm)
  obtain ⟨W, hW⟩ := IndexingSet.exists_lt V
  refine ⟨fun n n' e => ?_, fun a => ?_⟩
  · obtain ⟨r, hr⟩ := Quotient.exists_rep (GenLoop.homotopyClass ℓ ^ n)
    obtain ⟨r', hr'⟩ := Quotient.exists_rep (GenLoop.homotopyClass ℓ ^ n')
    have e' : GenLoop.Homotopic (loopMap (η.map V) (η.map_base V) (d + 1) r)
        (loopMap (η.map V) (η.map_base V) (d + 1) r') := by
      refine GenLoop.homotopyClass_eq_iff.1 ?_
      have h₁ (m : ℤ) := piMap_zpow (η.map V) (η.map_base V) d (GenLoop.homotopyClass ℓ) m
      exact (congrArg (piMap (η.map V) (η.map_base V) (d + 1)) hr).trans ((h₁ n).trans
        (e.trans ((h₁ n').symm.trans
          (congrArg (piMap (η.map V) (η.map_base V) (d + 1)) hr'.symm))))
    obtain ⟨H⟩ := e'
    obtain ⟨X, G, hG⟩ := hD.exists_loop_of_compactSpace H.toContinuousMap hW.le
    have hX : V.1 < X.1.1 := hW.trans_le X.2
    have key {p : I × (Fin (d + 1) → I)} {x : D.space V} (h : H p = η.map V x) :
        G p = D.adjoint V X.1 hX.le x :=
      hJ X.1 ((hG p).symm.trans ((congrArg (S.obj.adjoint V X.1 hX.le) h).trans (hη X.1 hX.le x)))
    have h₂ : GenLoop.Homotopic (loopMap (D.adjoint V X.1 hX.le) (D.adjoint_base V X.1 hX.le)
        (d + 1) r) (loopMap (D.adjoint V X.1 hX.le) (D.adjoint_base V X.1 hX.le) (d + 1) r') :=
      ⟨{  toFun := G
          continuous_toFun := G.continuous
          map_zero_left := fun u => key (H.apply_zero u)
          map_one_left := fun u => key (H.apply_one u)
          prop' := fun t u hu => key (H.eq_fst t hu) }⟩
    refine (bijective_zpow_adjoint hX hℓ).injective ?_
    have h₁ (m : ℤ) := piMap_zpow (D.adjoint V X.1 hX.le) (D.adjoint_base V X.1 hX.le) d
      (GenLoop.homotopyClass ℓ) m
    exact (h₁ n).symm.trans ((congrArg _ hr.symm).trans
      ((GenLoop.homotopyClass_eq_iff.2 h₂).trans ((congrArg _ hr').trans (h₁ n'))))
  · induction a using Quotient.inductionOn with
    | h q =>
      obtain ⟨X, g, hg⟩ := hD.exists_loop_of_compactSpace q.1 hW.le
      have hX : V.1 < X.1.1 := hW.trans_le X.2
      let g' : Ω^ (Fin (d + 1)) (D.Loop V.1 X.1) (GenLoop.constBased ∞ (D.base X.1)) :=
        ⟨g, fun u hu => hJ X.1 ((hg u).symm.trans ((congrArg (S.obj.adjoint V X.1 hX.le)
          (q.2 u hu)).trans ((S.obj.adjoint_base V X.1 hX.le).trans (hJ₀ X.1).symm)))⟩
      obtain ⟨n, hn⟩ := (bijective_zpow_adjoint hX hℓ).surjective (GenLoop.homotopyClass g')
      obtain ⟨r, hr⟩ := Quotient.exists_rep (GenLoop.homotopyClass ℓ ^ n)
      have h₁ : GenLoop.Homotopic (loopMap (D.adjoint V X.1 hX.le) (D.adjoint_base V X.1 hX.le)
          (d + 1) r) g' :=
        GenLoop.homotopyClass_eq_iff.1
          ((congrArg (piMap (D.adjoint V X.1 hX.le) _ (d + 1)) hr).trans
            ((piMap_zpow (D.adjoint V X.1 hX.le) _ d _ n).trans hn))
      obtain ⟨H⟩ := h₁
      let θ := (S.property V X.1 hX.le).homeomorph
      have h₂ : GenLoop.Homotopic (loopMap (η.map V) (η.map_base V) (d + 1) r) q :=
        ⟨{  toFun := fun p => θ.symm (J X.1 (H p))
            continuous_toFun := θ.symm.continuous.comp ((J X.1).continuous.comp H.continuous)
            map_zero_left := fun u => (congrArg (fun φ => θ.symm (J X.1 φ)) (H.apply_zero u)).trans
              ((congrArg θ.symm (hη X.1 hX.le (r u)).symm).trans (θ.symm_apply_apply _))
            map_one_left := fun u => (congrArg (fun φ => θ.symm (J X.1 φ)) (H.apply_one u)).trans
              ((congrArg θ.symm (hg u).symm).trans (θ.symm_apply_apply _))
            prop' := fun t u hu => (congrArg (fun φ => θ.symm (J X.1 φ)) (H.eq_fst t hu)).trans
              ((congrArg θ.symm (hη X.1 hX.le (r u)).symm).trans (θ.symm_apply_apply _)) }⟩
      exact ⟨n, (piMap_zpow (η.map V) (η.map_base V) d _ n).symm.trans ((congrArg _ hr.symm).trans
        (GenLoop.homotopyClass_eq_iff.2 h₂))⟩

/-- The homotopy group `π_0` of the sphere spectrum is infinite cyclic. -/
theorem exists_bijective_zpow_homotopyGroup [IsUniverse U] (V : A)
    (h : 0 ≤ 0 + (finrank ℝ V.1 : ℤ)) [hV : Fact (1 ≤ 0 + (finrank ℝ V.1 : ℤ))] :
    ∃ c : (sphereSpectrum A).homotopyGroup 0 V h, Function.Bijective fun n : ℤ => c ^ n := by
  have key (k : ℕ) (hk : finrank ℝ V.1 = k) [Nonempty (Fin k)] :
      ∃ c : HomotopyGroup (Fin k) ((sphereSpectrum A).obj.space V) ((sphereSpectrum A).obj.base V),
        Function.Bijective fun n : ℤ => c ^ n := by
    obtain _ | d := k
    · exact isEmptyElim (Classical.arbitrary (Fin 0))
    · obtain ⟨ℓ, hℓ, -⟩ := GenLoop.exists_isCollapse_onePoint hk
      exact ⟨_, bijective_zpow_sphereUnit V hℓ⟩
  have : Nonempty (Fin (0 + (finrank ℝ V.1 : ℤ)).toNat) := ⟨⟨0, by have := hV.out; omega⟩⟩
  exact key _ (by omega)

end CoordinateFree

end
