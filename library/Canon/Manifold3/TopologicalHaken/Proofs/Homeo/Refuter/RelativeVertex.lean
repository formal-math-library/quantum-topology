/-
Two isomorphisms in one choice, compared at a vertex.
-/
import Canon.Lemmas.LowDimensionalTopology.GraphSystems.Choices

/-!
# The relative automorphisms of the vertices

Two isomorphisms in one choice differ at each vertex by an automorphism of its group.  This keeps
the parity, carries each listed mirror to a conjugate, is a conjugation on each annular end and
the map of a matrix of determinant one, followed by a conjugation, at each toral end.  Where the
place of the choice allows only inner differences it is inner.

## Main definitions

* `LowDimensionalTopology.Refuter.IsRelative`: the automorphisms by which two isomorphisms differ.

## Main results

* `LowDimensionalTopology.Refuter.exists_isRelative`.
* `LowDimensionalTopology.Refuter.dartEquiv_eq`: the two move the darts alike.
* `LowDimensionalTopology.Refuter.IsRelative.isConj_mirror`, `LowDimensionalTopology.Refuter.IsRelative.exists_conj`,
  `LowDimensionalTopology.Refuter.IsRelative.exists_det_one`, `LowDimensionalTopology.Refuter.IsRelative.inner`.
-/

noncomputable section

open LowDimensionalTopology.GraphSystems Computability LowDimensionalTopology.AffineGluing

namespace LowDimensionalTopology.Refuter

variable {K K' : Type} [Group K] [Group K'] {n n' : ℕ} {D D' : Type}
  {Γ : GraphGroup K (Fin n) D} {Γ' : GraphGroup K' (Fin n') D'}
  {G : Fin n → Type} {G' : Fin n' → Type} [∀ v, Group (G v)] [∀ v, Group (G' v)]
  (X : MarkedGraph Γ G)

/-- The automorphisms of the vertices by which two isomorphisms of the graphs differ. -/
def IsRelative (I J : GraphGroup.Iso Γ Γ') (ρ : ∀ v, G v ≃* G v) : Prop :=
  ∀ v y, (I.grpEquiv v (X.equiv v (ρ v y)) : K') = J.grpEquiv v (X.equiv v y)

/-- Isomorphisms with one map of the vertices have relative automorphisms. -/
theorem exists_isRelative {I J : GraphGroup.Iso Γ Γ'}
    (hV : ∀ v, J.vertexEquiv v = I.vertexEquiv v) : ∃ ρ, IsRelative X I J ρ :=
  ⟨fun v => ((X.equiv v).trans ((J.grpEquiv v).trans
    (MulEquiv.subgroupCongr (congrArg Γ'.grp (hV v))))).trans
      ((I.grpEquiv v).symm.trans (X.equiv v).symm),
    fun v y => by simp [MulEquiv.subgroupCongr]; rfl⟩

/-- An isomorphism of marked vertices moved to an equal vertex. -/
theorem exists_transported {v : Fin n} {w w' : Fin n'} (h : w' = w) (ψ' : G v ≃* G' w') :
    ∃ ψ : G v ≃* G' w, ∀ P : ∀ u, (G v ≃* G' u) → Prop, P w' ψ' → P w ψ := by
  subst h
  exact ⟨ψ', fun _ hP => hP⟩

/-- Two actions on a toral end differ by the map of a matrix followed by a conjugation. -/
theorem exists_det_one_of_actsBy {H H' : Type} [Group H] [Group H'] {ψ ψ' : H ≃* H'}
    {m : TorusEnd →* H} {m' : MarkedEnd H'} {M M' : Matrix (Fin 2) (Fin 2) ℤ}
    (h : MarkedEnd.ActsBy ψ.toMonoidHom (.inl m) m' M)
    (h' : MarkedEnd.ActsBy ψ'.toMonoidHom (.inl m) m' M') (hdet : M.det = M'.det) :
    ∃ (w : H) (N : Matrix (Fin 2) (Fin 2) ℤ), N.det = 1 ∧
      ∀ y, ψ.symm (ψ' (m y)) = w * m (torusMap N y) * w⁻¹ := by
  rcases m' with m' | m'
  swap
  · exact h.elim
  obtain ⟨hM, x, hx⟩ := h
  obtain ⟨hM', x', hx'⟩ := h'
  refine ⟨ψ.symm (x' * x⁻¹), M⁻¹ * M', ?_, fun y => ?_⟩
  · rw [Matrix.det_mul, ← hdet, ← Matrix.det_mul, Matrix.nonsing_inv_mul M hM, Matrix.det_one]
  · have hy : torusMap M (torusMap (M⁻¹ * M') y) = torusMap M' y := by
      rw [← MonoidHom.comp_apply, ← torusMap_mul, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv M hM, Matrix.one_mul]
    apply ψ.injective
    have h1 := hx (torusMap (M⁻¹ * M') y)
    have h2 := hx' y
    simp only [MulEquiv.coe_toMonoidHom] at h1 h2
    rw [ψ.apply_symm_apply, map_mul, map_mul, map_inv, ψ.apply_symm_apply, h1, h2, hy]
    group

/-- Two equal actions on an end differ there by a conjugation. -/
theorem exists_conj_of_actsBy {H H' : Type} [Group H] [Group H'] {ψ ψ' : H ≃* H'}
    {m : MarkedEnd H} {m' : MarkedEnd H'} {M : Matrix (Fin 2) (Fin 2) ℤ}
    (h : m.ActsBy ψ.toMonoidHom m' M) (h' : m.ActsBy ψ'.toMonoidHom m' M) :
    ∃ w, ∀ z ∈ m.range, ψ.symm (ψ' z) = w * z * w⁻¹ := by
  have key : ∀ {A : Type} [Group A] {f : Matrix (Fin 2) (Fin 2) ℤ → A →* A} {a : A →* H}
      {a' : A →* H'}, GraphSystems.ActsBy f ψ.toMonoidHom a a' M →
      GraphSystems.ActsBy f ψ'.toMonoidHom a a' M →
      ∃ w, ∀ z ∈ a.range, ψ.symm (ψ' z) = w * z * w⁻¹ := by
    rintro A _ f a a' ⟨x, hx⟩ ⟨x', hx'⟩
    refine ⟨ψ.symm (x' * x⁻¹), ?_⟩
    rintro _ ⟨y, rfl⟩
    apply ψ.injective
    have h1 := hx y
    have h2 := hx' y
    simp only [MulEquiv.coe_toMonoidHom] at h1 h2
    rw [ψ.apply_symm_apply, map_mul, map_mul, map_inv, ψ.apply_symm_apply, h1, h2]
    group
  rcases m with m | m <;> rcases m' with m' | m'
  · exact key h.2 h'.2
  · exact h.elim
  · exact h.elim
  · exact key h.2 h'.2

variable {X} {X' : MarkedGraph Γ' G'} {T T' : EndsCode} {table : MemberTable}
  {lies : ∀ v w, ℕ → G v ≃* G' w → Prop}

section Choice

variable (hX : X.HasNumbers T) (htable : MarkedGraph.IsTable X X' T T' table lies) {c : Choice}
  (hc : c ∈ choices T T' table) {I J : GraphGroup.Iso Γ Γ'}
  (hI : MarkedGraph.InChoice X X' T table lies c I)
  (hJ : MarkedGraph.InChoice X X' T table lies c J)

include hI hJ in
/-- Isomorphisms in one choice move the vertices alike. -/
theorem vertexEquiv_eq (v : Fin n) : J.vertexEquiv v = I.vertexEquiv v :=
  Fin.ext ((hJ.vertex v).symm.trans (hI.vertex v))

include hX htable hc hI in
/-- The member of the choice at a vertex that is not absorbing is listed. -/
theorem member_spec {v : Fin n} (hv : (v : ℕ) ∉ T.2.1) :
    ((table.getD v []).getD (I.vertexEquiv v) [])[c.2.getD v 0]? = some (memberAt table c v) ∧
      IsMemberList (X.vertex v) (X'.vertex (I.vertexEquiv v))
        ((table.getD v []).getD (I.vertexEquiv v) []) (lies v (I.vertexEquiv v)) := by
  obtain ⟨-, -, hpos, -, -, habs, -⟩ := mem_choices.1 hc
  obtain ⟨-, -, hkept, -, -⟩ :=
    MarkedGraph.family_spec hX htable hpos habs (π := fun u => I.vertexEquiv u) hI.vertex
  exact ⟨(hkept v hv).1, htable.members v _ hv (hkept v hv).2.1⟩

include hX htable hc hI hJ

/-- **Isomorphisms in one choice move the darts alike.** -/
theorem dartEquiv_eq (d : D) : J.dartEquiv d = I.dartEquiv d := by
  have key : ∀ d, (Γ.src d : ℕ) ∉ T.2.1 → J.dartEquiv d = I.dartEquiv d := fun d hd => by
    obtain ⟨MI, -, -, hmI⟩ := hI.exists_data
    obtain ⟨MJ, -, -, hmJ⟩ := hJ.exists_data
    obtain ⟨-, σ, N, hin, hsame⟩ := hmI _ hd
    obtain ⟨-, σ', N', hin', hsame'⟩ := hmJ _ hd
    obtain ⟨hmem, hlist⟩ := member_spec hX htable hc hI hd
    obtain ⟨x, hx⟩ := hin.agrees
    obtain ⟨x', hx'⟩ := hin'.agrees
    refine X'.num_injective ?_
    rw [← (hsame d rfl).1, ← (hsame' d rfl).1]
    exact (hlist.agree_end _ (List.mem_of_getElem? hmem) x' x σ' σ N' N hx' hx _ (X.num_mem d)).1
  by_cases hd : (Γ.src d : ℕ) ∈ T.2.1
  · obtain ⟨d₀, -, huniq, hne⟩ := hX.absorbing_dart _ hd
    obtain rfl := huniq d rfl
    rw [← Γ.rev_rev d, ← I.rev_eq, ← J.rev_eq, key _ hne]
  · exact key d hd

variable {ρ : ∀ v, G v ≃* G v} (hρ : IsRelative X I J ρ)
include hρ

omit hX htable hc in
/-- The data of the two isomorphisms at one vertex, in one group. -/
theorem IsRelative.exists_data (v : Fin n) :
    ∃ ψ' : G v ≃* G' (I.vertexEquiv v), (∀ y, (X.vertexMap X' I v).symm (ψ' y) = ρ v y) ∧
      KeepsParity (X.vertex v) (X'.vertex _) ψ' ∧
      ((v : ℕ) ∉ T.2.1 → lies v _ (c.2.getD v 0) ψ' ∧ ∃ σ N,
        InMember (X.vertex v) (X'.vertex _) (memberAt table c v) ψ' σ N) := by
  obtain ⟨ψ', hψ'⟩ := exists_transported (vertexEquiv_eq hI hJ v) (X.vertexMap X' J v)
  obtain ⟨M, -, -, hm⟩ := hJ.exists_data
  refine ⟨ψ', fun y => ?_, hψ' (fun u ψ => KeepsParity (X.vertex v) (X'.vertex u) ψ) (hJ.parity v),
    fun hv => hψ' (fun u ψ => lies v u (c.2.getD v 0) ψ ∧ ∃ σ N,
      InMember (X.vertex v) (X'.vertex u) (memberAt table c v) ψ σ N) ⟨(hm v hv).1, ?_⟩⟩
  · have h := hψ' (fun u ψ => (X'.incl u (ψ y) : K') = J.grpEquiv v (X.equiv v y))
      (X.incl_vertexMap X' J v y)
    apply (X.vertexMap X' I v).injective
    rw [MulEquiv.apply_symm_apply]
    refine X'.injective_incl _ (h.trans ?_)
    rw [MarkedGraph.incl_vertexMap, hρ]
  · obtain ⟨σ, N, hin, -⟩ := (hm v hv).2
    exact ⟨σ, N, hin⟩

omit hX htable hc in
/-- The relative automorphisms keep the parity. -/
theorem IsRelative.keepsParity (v : Fin n) :
    KeepsParity (X.vertex v) (X.vertex v) (ρ v) := fun y => by
  obtain ⟨ψ', hψ', hpar, -⟩ := hρ.exists_data hI hJ v
  rw [← hψ', ← hI.parity v, MulEquiv.apply_symm_apply, hpar]

/-- **A listed mirror goes to a conjugate.** -/
theorem IsRelative.isConj_mirror {v : Fin n} (hv : (v : ℕ) ∉ T.2.1) {j : ℕ}
    (hj : j ∈ (X.vertex v).mirrors) :
    IsConj ((X.vertex v).mirror j) (ρ v ((X.vertex v).mirror j)) := by
  obtain ⟨ψ', hψ', -, hin⟩ := hρ.exists_data hI hJ v
  obtain ⟨-, σ', N', hin'⟩ := hin hv
  obtain ⟨M, -, -, hm⟩ := hI.exists_data
  obtain ⟨-, σ, N, hin₀, -⟩ := hm v hv
  obtain ⟨hmem, hlist⟩ := member_spec hX htable hc hI hv
  obtain ⟨j₁, -, hk₁, h₁⟩ := hin₀.mirrors j hj
  obtain ⟨j₂, -, hk₂, h₂⟩ := hin'.mirrors j hj
  obtain rfl := hlist.mirror_fun _ (List.mem_of_getElem? hmem) j j₁ j₂ hk₁ hk₂
  have h := (X.vertexMap X' I v).symm.toMonoidHom.map_isConj (h₁.trans h₂.symm)
  simpa [hψ'] using h

/-- **At an annular end it is a conjugation.** -/
theorem IsRelative.exists_conj {v : Fin n} (hv : (v : ℕ) ∉ T.2.1) {e : ℕ}
    (he : e ∈ (X.vertex v).ends) (hright : ((X.vertex v).mark e).isRight) :
    ∃ w, ∀ z ∈ ((X.vertex v).mark e).range, ρ v z = w * z * w⁻¹ := by
  obtain ⟨ψ', hψ', -, hin⟩ := hρ.exists_data hI hJ v
  obtain ⟨-, σ', N', hin'⟩ := hin hv
  obtain ⟨M, -, -, hm⟩ := hI.exists_data
  obtain ⟨-, σ, N, hin₀, -⟩ := hm v hv
  obtain ⟨hmem, hlist⟩ := member_spec hX htable hc hI hv
  obtain ⟨x, hx⟩ := hin₀.agrees
  obtain ⟨x', hx'⟩ := hin'.agrees
  obtain ⟨hσ, -, hN⟩ := hlist.agree_end _ (List.mem_of_getElem? hmem) x x' σ σ' N N' hx hx' e he
  have h₀ := (hin₀.actsOnEnds e he).2
  rw [hσ, hN hright] at h₀
  obtain ⟨w, hw⟩ := exists_conj_of_actsBy h₀ (hin'.actsOnEnds e he).2
  exact ⟨w, fun z hz => by rw [← hψ', hw z hz]⟩

/-- **At a toral end it is a matrix of determinant one, followed by a conjugation.**  The end is
one at a vertex that is not absorbing, or that of a dart. -/
theorem IsRelative.exists_det_one {v : Fin n} {e : ℕ}
    (he : (v : ℕ) ∉ T.2.1 ∧ e ∈ (X.vertex v).ends ∨ ∃ d, Γ.src d = v ∧ X.num d = e)
    {m : TorusEnd →* G v} (hleft : (X.vertex v).mark e = .inl m) :
    ∃ (w : G v) (N : Matrix (Fin 2) (Fin 2) ℤ), N.det = 1 ∧
      ∀ y, ρ v (m y) = w * m (torusMap N y) * w⁻¹ := by
  obtain ⟨MI, hMI, hglue, hmI⟩ := hI.exists_data
  by_cases hv : (v : ℕ) ∈ T.2.1
  · obtain ⟨d, rfl, rfl⟩ := he.resolve_left fun h => h.1 hv
    obtain ⟨d₀, -, huniq, hne⟩ := hX.absorbing_dart _ hv
    obtain rfl := huniq d rfl
    obtain ⟨MJ, hMJ, hglueJ, hmJ⟩ := hJ.exists_data
    -- across the dart the equations of the gluing carry the determinant
    have hrev : (MI (Γ.rev d)).det = (MJ (Γ.rev d)).det := by
      obtain ⟨hmem, hlist⟩ := member_spec hX htable hc hI (v := Γ.tgt d) hne
      obtain ⟨-, σ, N, hin₀, hsame⟩ := hmI _ hne
      obtain ⟨-, σ', N', hin', hsame'⟩ := hmJ _ hne
      obtain ⟨x, hx⟩ := hin₀.agrees
      obtain ⟨x', hx'⟩ := hin'.agrees
      rw [← (hsame _ rfl).2, ← (hsame' _ rfl).2]
      exact (hlist.agree_end _ (List.mem_of_getElem? hmem) x x' σ σ' N N' hx hx' _
        (X.num_mem (Γ.rev d))).2.1
    have h1 := congrArg Matrix.det (hglue d)
    have h2 := congrArg Matrix.det (hglueJ d)
    rw [dartEquiv_eq hX htable hc hI hJ, Matrix.det_mul, Matrix.det_mul] at h2
    rw [Matrix.det_mul, Matrix.det_mul, hrev, ← h2] at h1
    have hdet : (MI d).det = (MJ d).det := mul_left_cancel₀
      (Matrix.isUnit_det_of_left_inverse (X'.mat_rev_mul _)).ne_zero h1
    obtain ⟨ψ', hψ'⟩ := exists_transported (vertexEquiv_eq hI hJ (Γ.src d))
      (X.vertexMap X' J (Γ.src d))
    have hJ' := hψ' (fun u ψ => ((X.vertex _).mark (X.num d)).ActsBy ψ.toMonoidHom
      ((X'.vertex u).mark (X'.num (J.dartEquiv d))) (MJ d)) (hMJ d)
    have hI' := hMI d
    rw [dartEquiv_eq hX htable hc hI hJ] at hJ'
    rw [hleft] at hI' hJ'
    obtain ⟨w, N, hN, hw⟩ := exists_det_one_of_actsBy hI' hJ' hdet
    refine ⟨w, N, hN, fun y => ?_⟩
    rw [← hw]
    apply (X.vertexMap X' I (Γ.src d)).injective
    rw [MulEquiv.apply_symm_apply]
    refine X'.injective_incl _ ?_
    rw [MarkedGraph.incl_vertexMap, hρ]
    exact (hψ' (fun u ψ => (X'.incl u (ψ (m y)) : K') = J.grpEquiv _ (X.equiv _ (m y)))
      (X.incl_vertexMap X' J _ _)).symm
  · have he' : e ∈ (X.vertex v).ends := by
      rcases he with h | ⟨d, rfl, rfl⟩
      exacts [h.2, X.num_mem d]
    obtain ⟨-, σ, N, hin₀, -⟩ := hmI v hv
    obtain ⟨ψ', hψ', -, hin⟩ := hρ.exists_data hI hJ v
    obtain ⟨-, σ', N', hin'⟩ := hin hv
    obtain ⟨hmem, hlist⟩ := member_spec hX htable hc hI hv
    obtain ⟨x, hx⟩ := hin₀.agrees
    obtain ⟨x', hx'⟩ := hin'.agrees
    obtain ⟨hσ, hdet, -⟩ :=
      hlist.agree_end _ (List.mem_of_getElem? hmem) x x' σ σ' N N' hx hx' e he'
    have h₀ := (hin₀.actsOnEnds e he').2
    have h' := (hin'.actsOnEnds e he').2
    rw [hσ] at h₀
    rw [hleft] at h₀ h'
    obtain ⟨w, N₁, hN, hw⟩ := exists_det_one_of_actsBy h₀ h' hdet
    exact ⟨w, N₁, hN, fun y => by rw [← hψ', hw]⟩

omit hX htable hc in
/-- **Where a place allows only inner differences, it is inner.** -/
theorem IsRelative.inner {v : Fin n} (hv : (v : ℕ) ∉ T.2.1)
    (hinner : ∀ ψ ψ' σ σ' M M', lies v (I.vertexEquiv v) (c.2.getD v 0) ψ →
      lies v (I.vertexEquiv v) (c.2.getD v 0) ψ' →
      InMember (X.vertex v) (X'.vertex _) (memberAt table c v) ψ σ M →
      InMember (X.vertex v) (X'.vertex _) (memberAt table c v) ψ' σ' M' →
      KeepsParity (X.vertex v) (X'.vertex _) ψ → KeepsParity (X.vertex v) (X'.vertex _) ψ' →
        ∃ x, ∀ g, ψ' g = x * ψ g * x⁻¹) :
    ∃ w, ∀ y, ρ v y = w * y * w⁻¹ := by
  obtain ⟨ψ', hψ', hpar, hin⟩ := hρ.exists_data hI hJ v
  obtain ⟨hlies', σ', N', hin'⟩ := hin hv
  obtain ⟨M, -, -, hm⟩ := hI.exists_data
  obtain ⟨hlies, σ, N, hin₀, -⟩ := hm v hv
  obtain ⟨x, hx⟩ := hinner _ _ _ _ _ _ hlies hlies' hin₀ hin' (hI.parity v) hpar
  refine ⟨(X.vertexMap X' I v).symm x, fun y => ?_⟩
  rw [← hψ', hx, map_mul, map_mul, map_inv, MulEquiv.symm_apply_apply]

end Choice

end LowDimensionalTopology.Refuter
