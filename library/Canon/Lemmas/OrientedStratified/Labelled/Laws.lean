/-
Laws of gluing and disjoint union for labelled stratified bordisms.
-/
import Canon.Lemmas.OrientedStratified.Labelled.Basic

/-!
# Laws of labelled bordisms

The laws of gluing and disjoint union of stratified bordisms hold with labels, since the
homeomorphisms that prove them keep the labels.

* `OrientedStratified.LabelledBord.comp_assoc`, `OrientedStratified.LabelledBord.cylinder_comp`,
  `OrientedStratified.LabelledBord.comp_cylinder`: the laws of a category.
* `OrientedStratified.LabelledBord.sum_comp`: disjoint union commutes with gluing.
* `OrientedStratified.LabelledBord.comp_ofHomeo`, `OrientedStratified.LabelledBord.ofHomeo_comp`:
  gluing the cylinder of an isomorphism reparametrises an end.
-/

universe u v

noncomputable section

namespace OrientedStratified

variable {Λ : Type v} {n : ℕ}

namespace LabelledClosed

variable {M N P M' N' : LabelledClosed.{u} Λ n}

theorem IsIso.sumCongr {e : M.carrier ≃ₜ M'.carrier} {e' : N.carrier ≃ₜ N'.carrier}
    (he : IsIso M M' e) (he' : IsIso N N' e') : IsIso (M.sum N) (M'.sum N') (e.sumCongr e') :=
  ⟨he.isIso.sumCongr he'.isIso, Sum.rec he.label_eq he'.label_eq⟩

theorem isIso_sumComm (M N : LabelledClosed.{u} Λ n) :
    IsIso (M.sum N) (N.sum M) (Homeomorph.sumComm M.carrier N.carrier) :=
  ⟨Closed.isIso_sumComm _ _, Sum.rec (fun _ => rfl) fun _ => rfl⟩

theorem isIso_sumAssoc (M N P : LabelledClosed.{u} Λ n) :
    IsIso ((M.sum N).sum P) (M.sum (N.sum P))
      (Homeomorph.sumAssoc M.carrier N.carrier P.carrier) :=
  ⟨Closed.isIso_sumAssoc _ _ _, Sum.rec (Sum.rec (fun _ => rfl) fun _ => rfl) fun _ => rfl⟩

instance : IsEmpty (empty.{u} Λ n).carrier := inferInstanceAs (IsEmpty PEmpty)

theorem isIso_emptySum (M : LabelledClosed.{u} Λ n) :
    IsIso ((empty Λ n).sum M) M (Homeomorph.emptySum M.carrier (empty Λ n).carrier) :=
  ⟨Closed.isIso_emptySum _, Sum.rec (fun x => isEmptyElim x) fun _ => rfl⟩

theorem isIso_sumEmpty (M : LabelledClosed.{u} Λ n) :
    IsIso (M.sum (empty Λ n)) M (Homeomorph.sumEmpty M.carrier (empty Λ n).carrier) :=
  ⟨Closed.isIso_sumEmpty _, Sum.rec (fun _ => rfl) fun x => isEmptyElim x⟩

end LabelledClosed

namespace LabelledBord

variable {M N P Q M' N' P' Q' M'' N'' : LabelledClosed.{u} Λ n}

/-- Gluing respects equivalence. -/
theorem comp_congr {W W' : LabelledBord M N} {V V' : LabelledBord N P} (h : Equiv W W')
    (h' : Equiv V V') : Equiv (W.comp V) (W'.comp V') := by
  obtain ⟨f, hf, lf⟩ := h
  obtain ⟨g, hg, lg⟩ := h'
  obtain ⟨k, hk, hl, hr⟩ := Bord.IsEquiv.exists_comp hf hg
  refine ⟨k, hk, fun x => ?_⟩
  rcases GluedSpace.exists_inl_or_inr x with ⟨p, rfl⟩ | ⟨p, rfl⟩
  · exact (congrArg (W'.comp V').label (hl p)).trans (lf p)
  · exact (congrArg (W'.comp V').label (hr p)).trans (lg p)

/-- Gluing is associative up to equivalence. -/
theorem comp_assoc (W : LabelledBord M N) (V : LabelledBord N P) (U : LabelledBord P Q) :
    Equiv ((W.comp V).comp U) (W.comp (V.comp U)) := by
  refine ⟨_, Bord.isEquiv_comp_assoc W.toBord V.toBord U.toBord, fun x => ?_⟩
  rcases GluedSpace.exists_inl_or_inr x with ⟨p, rfl⟩ | ⟨p, rfl⟩
  · rcases GluedSpace.exists_inl_or_inr p with ⟨q, rfl⟩ | ⟨q, rfl⟩ <;> rfl
  · rfl

/-- The cylinder is a left unit up to equivalence. -/
theorem cylinder_comp (W : LabelledBord M N) : Equiv ((cylinder M).comp W) W := by
  obtain ⟨h, hh, hl, hr⟩ :=
    Bord.exists_isEquiv_cylinder_comp W.toBord W.label M.label W.label_in
  refine ⟨h, hh, fun x => ?_⟩
  rcases GluedSpace.exists_inl_or_inr x with ⟨p, rfl⟩ | ⟨p, rfl⟩
  exacts [hl p, hr p]

/-- The cylinder is a right unit up to equivalence. -/
theorem comp_cylinder (W : LabelledBord M N) : Equiv (W.comp (cylinder N)) W := by
  obtain ⟨h, hh, hl, hr⟩ :=
    Bord.exists_isEquiv_comp_cylinder W.toBord W.label N.label W.label_out
  refine ⟨h, hh, fun x => ?_⟩
  rcases GluedSpace.exists_inl_or_inr x with ⟨p, rfl⟩ | ⟨p, rfl⟩
  exacts [hl p, hr p]

/-- Reparametrising an end respects equivalence. -/
theorem mapOut_congr {W W' : LabelledBord M N} (h : Equiv W W') (e : N.carrier ≃ₜ N'.carrier)
    (he : LabelledClosed.IsIso N N' e) : Equiv (W.mapOut e he) (W'.mapOut e he) := by
  obtain ⟨f, ⟨hf, δ, hδ, hi, ho⟩, lf⟩ := h
  exact ⟨f, ⟨hf, δ, hδ, hi, fun p hp => ho (e.symm p.1, p.2) hp⟩, lf⟩

/-- Reparametrising by an equal map gives an equivalent bordism. -/
theorem mapOut_ext (W : LabelledBord M N) {e e' : N.carrier ≃ₜ N'.carrier}
    (he : LabelledClosed.IsIso N N' e) (he' : LabelledClosed.IsIso N N' e') (h : e = e') :
    Equiv (W.mapOut e he) (W.mapOut e' he') := by
  subst h
  exact equiv_equivalence.refl _

/-- Reparametrising by the identity changes nothing. -/
theorem mapOut_refl (W : LabelledBord M N) : Equiv (W.mapOut _ (LabelledClosed.isIso_refl N)) W :=
  ⟨_, Bord.isEquiv_refl W.toBord, fun _ => rfl⟩

/-- Gluing the cylinder of an isomorphism after a bordism reparametrises its outgoing end. -/
theorem comp_ofHomeo (W : LabelledBord M N) (e : N.carrier ≃ₜ N'.carrier)
    (he : LabelledClosed.IsIso N N' e) : Equiv (W.comp (ofHomeo e he)) (W.mapOut e he) :=
  equiv_equivalence.trans ⟨_, Bord.isEquiv_refl ((W.comp (cylinder N)).mapOut e he).toBord,
    fun _ => rfl⟩ (mapOut_congr (comp_cylinder W) e he)

/-- An isomorphism moves from one side of a seam to the other. -/
theorem mapOut_comp (W : LabelledBord M N) (V : LabelledBord N' P) (e : N.carrier ≃ₜ N'.carrier)
    (he : LabelledClosed.IsIso N N' e) :
    Equiv ((W.mapOut e he).comp V) (W.comp (V.mapIn e he)) := by
  obtain ⟨h, hh, hl, hr⟩ := Bord.exists_isEquiv_mapOut_comp W.toBord V.toBord e he.isIso
  refine ⟨h, hh, fun x => ?_⟩
  rcases GluedSpace.exists_inl_or_inr x with ⟨p, rfl⟩ | ⟨p, rfl⟩
  · exact congrArg (W.comp (V.mapIn e he)).label (hl p)
  · exact congrArg (W.comp (V.mapIn e he)).label (hr p)

/-- Gluing the cylinder of an isomorphism before a bordism reparametrises its incoming end. -/
theorem ofHomeo_comp (W : LabelledBord N P) (e : M.carrier ≃ₜ N.carrier)
    (he : LabelledClosed.IsIso M N e) : Equiv ((ofHomeo e he).comp W) (W.mapIn e he) :=
  equiv_equivalence.trans (mapOut_comp (cylinder M) W e he) (cylinder_comp (W.mapIn e he))

/-- The cylinders of isomorphisms compose as the isomorphisms do. -/
theorem ofHomeo_trans (e : M.carrier ≃ₜ N.carrier) (he : LabelledClosed.IsIso M N e)
    (e' : N.carrier ≃ₜ P.carrier) (he' : LabelledClosed.IsIso N P e') :
    Equiv ((ofHomeo e he).comp (ofHomeo e' he')) (ofHomeo (e.trans e') (he.trans he')) :=
  equiv_equivalence.trans (comp_ofHomeo (ofHomeo e he) e' he')
    ⟨_, Bord.isEquiv_refl (ofHomeo (e.trans e') (he.trans he')).toBord, fun _ => rfl⟩

/-- Disjoint union respects equivalence. -/
theorem sum_congr {W W' : LabelledBord M N} {V V' : LabelledBord M' N'} (h : Equiv W W')
    (h' : Equiv V V') : Equiv (W.sum V) (W'.sum V') :=
  have ⟨_, hf, lf⟩ := h
  have ⟨_, hg, lg⟩ := h'
  ⟨_, Bord.IsEquiv.sumCongr hf hg, Sum.rec lf lg⟩

/-- The cylinder of a disjoint union is the disjoint union of the cylinders. -/
theorem sum_cylinder (M N : LabelledClosed.{u} Λ n) :
    Equiv ((cylinder M).sum (cylinder N)) (cylinder (M.sum N)) :=
  ⟨_, Bord.isEquiv_sum_cylinder M.toClosed N.toClosed, Sum.rec (fun _ => rfl) fun _ => rfl⟩

/-- The disjoint union of two cylinders of isomorphisms. -/
theorem sum_ofHomeo (e : M.carrier ≃ₜ N.carrier) (he : LabelledClosed.IsIso M N e)
    (e' : M'.carrier ≃ₜ N'.carrier) (he' : LabelledClosed.IsIso M' N' e') :
    Equiv ((ofHomeo e he).sum (ofHomeo e' he')) (ofHomeo (e.sumCongr e') (he.sumCongr he')) := by
  have h : Equiv ((ofHomeo e he).sum (ofHomeo e' he'))
      (((cylinder M).sum (cylinder M')).mapOut _ (he.sumCongr he')) := by
    refine ⟨Homeomorph.refl _, ⟨fun x => Stratification.isIsoAt_id _ x, 1, one_pos, ?_, ?_⟩,
      fun _ => rfl⟩
    · rintro ⟨y | y, t⟩ - <;> rfl
    · rintro ⟨y | y, t⟩ - <;> rfl
  exact equiv_equivalence.trans h (mapOut_congr (sum_cylinder M M') _ (he.sumCongr he'))

/-- Disjoint union commutes with gluing. -/
theorem sum_comp (W : LabelledBord M N) (V : LabelledBord N P) (W' : LabelledBord M' N')
    (V' : LabelledBord N' P') :
    Equiv ((W.sum W').comp (V.sum V')) ((W.comp V).sum (W'.comp V')) := by
  obtain ⟨h, hh, hl, hr⟩ :=
    Bord.exists_isEquiv_sum_comp W.toBord V.toBord W'.toBord V'.toBord
  refine ⟨h, hh, fun x => ?_⟩
  rcases GluedSpace.exists_inl_or_inr x with ⟨p | p, rfl⟩ | ⟨p | p, rfl⟩
  · exact congrArg ((W.comp V).sum (W'.comp V')).label (hl (.inl p))
  · exact congrArg ((W.comp V).sum (W'.comp V')).label (hl (.inr p))
  · exact congrArg ((W.comp V).sum (W'.comp V')).label (hr (.inl p))
  · exact congrArg ((W.comp V).sum (W'.comp V')).label (hr (.inr p))

/-- The braiding is natural. -/
theorem sum_comm (W : LabelledBord M N) (W' : LabelledBord M' N') :
    Equiv ((W.sum W').mapOut _ (LabelledClosed.isIso_sumComm N N'))
      ((W'.sum W).mapIn _ (LabelledClosed.isIso_sumComm M M')) :=
  ⟨_, Bord.isEquiv_sum_comm W.toBord W'.toBord, Sum.rec (fun _ => rfl) fun _ => rfl⟩

/-- The associator is natural. -/
theorem sum_assoc (W : LabelledBord M N) (W' : LabelledBord M' N') (W'' : LabelledBord M'' N'') :
    Equiv (((W.sum W').sum W'').mapOut _ (LabelledClosed.isIso_sumAssoc N N' N''))
      ((W.sum (W'.sum W'')).mapIn _ (LabelledClosed.isIso_sumAssoc M M' M'')) :=
  ⟨_, Bord.isEquiv_sum_assoc W.toBord W'.toBord W''.toBord,
    Sum.rec (Sum.rec (fun _ => rfl) fun _ => rfl) fun _ => rfl⟩

/-- The left unitor is natural. -/
theorem empty_sum (W : LabelledBord M N) :
    Equiv (((cylinder (.empty Λ n)).sum W).mapOut _ (LabelledClosed.isIso_emptySum N))
      (W.mapIn _ (LabelledClosed.isIso_emptySum M)) :=
  ⟨_, Bord.isEquiv_empty_sum W.toBord, Sum.rec (fun x => isEmptyElim x.1) fun _ => rfl⟩

/-- The right unitor is natural. -/
theorem sum_empty (W : LabelledBord M N) :
    Equiv ((W.sum (cylinder (.empty Λ n))).mapOut _ (LabelledClosed.isIso_sumEmpty N))
      (W.mapIn _ (LabelledClosed.isIso_sumEmpty M)) :=
  ⟨_, Bord.isEquiv_sum_empty W.toBord, Sum.rec (fun _ => rfl) fun x => isEmptyElim x.1⟩

end LabelledBord

end OrientedStratified
